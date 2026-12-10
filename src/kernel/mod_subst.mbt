// Port of kernel/mod_subst.ml: delta resolvers and substitutions of module
// paths in names and terms.
//
// Simplifications with respect to the OCaml code:
//
// * Constants and mutual inductives are plain [KerName]s (names.mbt) instead
//   of (user, canonical) pairs. The single name we keep is the *canonical*
//   one, since that is the key used by the environment. Consequently
//   [Constant.make kn (kn_of_delta reso kn)] collapses to the canonical part
//   [kn_of_delta reso kn] ([constant_of_delta_kn], [mind_of_delta_kn]), and
//   [subst_con0]/[subst_mind] behave as the OCaml functions on a name whose
//   user and canonical parts coincide: the module path is substituted and the
//   result is resolved through the delta resolver of the substitution.
//   (The OCaml corner case of a name whose user part is substituted while its
//   canonical part is not cannot arise.)
// * The phantom kind parameter of ['a delta_resolver] (mod_body / mod_type /
//   mod_subst) is dropped: there is a single [DeltaResolver] type. Only
//   substitution resolvers carry inlining payloads; [forget_inline_delta_resolver]
//   and [of_body_delta_resolver] drop them as in OCaml. The [inline_handler]
//   GADT becomes a Bool ([keep_inline]).
// * [ModPath.Map]/[KerName.Map] are immutable sorted maps. The iteration order
//   of [ModPath] keys follows the derived [Compare] of [ModPath], which differs
//   from OCaml's [ModPath.compare]; this only matters for the order in which
//   colliding bindings are merged in [join].
// * Physical-equality sharing ([==], [Smart.map]) is replaced by structural
//   equality where it decides control flow and is otherwise dropped.
// * Pretty-printing functions ([debug_pr_*]) only exist in their string form.

///|
/// Names.MPbound
pub fn mp_bound(mbid : MBId) -> ModPath {
  MPbound(mbid)
}

///|
/// [Some(mbid)] iff [mp] is [MPbound mbid].
pub fn mp_bound_id(mp : ModPath) -> MBId? {
  match mp {
    MPbound(mbid) => Some(mbid)
    _ => None
  }
}

///|
/// Mod_subst.mp_in_mp (= Names.ModPath.subpath): [mp] is a prefix of [mp2].
pub fn mp_in_mp(mp : ModPath, mp2 : ModPath) -> Bool {
  if mp == mp2 {
    true
  } else {
    match mp2 {
      MPdot(mp2, _) => mp_in_mp(mp, mp2)
      MPfile(_) | MPbound(_) => false
    }
  }
}

// ---------------------------------------------------------------------------
// Abstracted terms

///|
/// UVars.univ_abstracted: a value under a universe binder.
#derive(Eq, Debug)
pub(all) struct UnivAbstracted[A] {
  univ_abstracted_value : A
  univ_abstracted_binder : AbstractContext
}

///|
/// UVars.map_univ_abstracted
pub fn[A, B] UnivAbstracted::map(
  self : UnivAbstracted[A],
  f : (A) -> B raise?,
) -> UnivAbstracted[B] raise? {
  {
    univ_abstracted_value: f(self.univ_abstracted_value),
    univ_abstracted_binder: self.univ_abstracted_binder,
  }
}

///|
/// Vars.univ_instantiate_constr
pub fn univ_instantiate_constr(
  u : Instance,
  c : UnivAbstracted[Constr],
) -> Constr {
  guard eq_sizes(u.length(), c.univ_abstracted_binder.size()) else {
    abort("univ_instantiate_constr: instance size mismatch")
  }
  subst_instance_constr(u, c.univ_abstracted_value)
}

// ---------------------------------------------------------------------------
// Delta resolvers

///|
/// The modpath part of a resolver holds two kinds of statements.
/// - [p ↦ MPequiv q] states that [q] is the canonical name of [p].
/// - [p ↦ MPlift] states that [p] is a bound name that should be left
///   untouched by substitution.
#derive(Eq, Debug)
pub(all) enum MpHint {
  MPequiv(ModPath)
  MPlift
}

///|
/// Mod_subst.delta_resolver (Deltamap.t). Invariants: all keys [mp] of
/// [mmap] satisfy [root ⊆ mp]; all keys [kn] of [kmap]/[imap] satisfy
/// [root ⊆ modpath(kn)]; [kmap] only relates names with the same label.
#derive(Eq, Debug)
pub(all) struct DeltaResolver {
  root : ModPath
  mmap : @sorted_map.SortedMap[ModPath, MpHint]
  kmap : @sorted_map.SortedMap[KerName, KerName]
  imap : @sorted_map.SortedMap[KerName, UnivAbstracted[Constr]]
}

///|
/// Deltamap.empty
pub fn DeltaResolver::empty(root : ModPath) -> DeltaResolver {
  {
    root,
    mmap: @sorted_map.SortedMap::empty(),
    kmap: @sorted_map.SortedMap::empty(),
    imap: @sorted_map.SortedMap::empty(),
  }
}

///|
/// Deltamap.forget_inline
pub fn DeltaResolver::forget_inline(self : DeltaResolver) -> DeltaResolver {
  { ..self, imap: @sorted_map.SortedMap::empty(), }
}

///|
/// Deltamap.add_kn
pub fn DeltaResolver::add_kn(
  self : DeltaResolver,
  kn : KerName,
  kn2 : KerName,
) -> DeltaResolver {
  guard mp_in_mp(self.root, kn.modpath) else {
    abort(
      "Deltamap.add_kn: \{kn.to_string()} not under \{self.root.to_string()}",
    )
  }
  { ..self, kmap: self.kmap.insert(kn, kn2), }
}

///|
/// Deltamap.add_inl
pub fn DeltaResolver::add_inl(
  self : DeltaResolver,
  kn : KerName,
  inl : UnivAbstracted[Constr],
) -> DeltaResolver {
  guard mp_in_mp(self.root, kn.modpath) else {
    abort(
      "Deltamap.add_inl: \{kn.to_string()} not under \{self.root.to_string()}",
    )
  }
  { ..self, imap: self.imap.insert(kn, inl), }
}

///|
/// Deltamap.add_mp_hint
pub fn DeltaResolver::add_mp_hint(
  self : DeltaResolver,
  mp : ModPath,
  hint : MpHint,
) -> DeltaResolver {
  guard mp_in_mp(self.root, mp) else {
    abort(
      "Deltamap.add_mp_hint: \{mp.to_string()} not under \{self.root.to_string()}",
    )
  }
  { ..self, mmap: self.mmap.insert(mp, hint), }
}

///|
/// Deltamap.find_mp_opt
pub fn DeltaResolver::find_mp_opt(
  self : DeltaResolver,
  mp : ModPath,
) -> MpHint? {
  self.mmap.get(mp)
}

///|
/// Deltamap.find_kn_opt
pub fn DeltaResolver::find_kn_opt(
  self : DeltaResolver,
  kn : KerName,
) -> KerName? {
  self.kmap.get(kn)
}

///|
/// Deltamap.find_inl_opt
pub fn DeltaResolver::find_inl_opt(
  self : DeltaResolver,
  kn : KerName,
) -> UnivAbstracted[Constr]? {
  self.imap.get(kn)
}

///|
/// Deltamap.fold: inlining data first, then kernames, then modpaths.
pub fn[A] DeltaResolver::fold(
  self : DeltaResolver,
  fmp : (ModPath, MpHint, A) -> A raise?,
  fkn : (KerName, KerName, A) -> A raise?,
  finl : (KerName, UnivAbstracted[Constr], A) -> A raise?,
  accu : A,
) -> A raise? {
  let accu = self.imap.fold(init=accu, (acc, k, v) => finl(k, v, acc))
  let accu = self.kmap.fold(init=accu, (acc, k, v) => fkn(k, v, acc))
  self.mmap.fold(init=accu, (acc, k, v) => fmp(k, v, acc))
}

///|
/// Deltamap.join: add all the bindings of [self] to [other].
pub fn DeltaResolver::join(
  self : DeltaResolver,
  other : DeltaResolver,
) -> DeltaResolver {
  self.fold(
    (mp, h, r) => r.add_mp_hint(mp, h),
    (kn, kn2, r) => r.add_kn(kn, kn2),
    (kn, inl, r) => r.add_inl(kn, inl),
    other,
  )
}

///|
/// Deltamap.reroot: keep only data that is relevant for names with a
/// modpath ⊇ root.
pub fn DeltaResolver::reroot(
  self : DeltaResolver,
  root : ModPath,
) -> DeltaResolver {
  if root == self.root {
    return self
  }
  guard mp_in_mp(self.root, root) else { abort("Deltamap.reroot") }
  let mm = self.mmap
  let mut glb : (ModPath, MpHint)? = None
  let mut mm2 : @sorted_map.SortedMap[ModPath, MpHint] = @sorted_map.SortedMap::empty()
  for mp, data in mm {
    if mp_in_mp(root, mp) {
      mm2 = mm2.insert(mp, data)
    } else if mp_in_mp(mp, root) {
      glb = match glb {
        None => Some((mp, data))
        Some((g, _)) as old =>
          if mp_in_mp(g, mp) {
            Some((mp, data))
          } else {
            old
          }
      }
    }
  }
  match glb {
    None => ()
    Some((glb, data)) =>
      if !mm.contains(root) {
        match data {
          MPlift => mm2 = mm2.insert(root, MPlift)
          MPequiv(data) => {
            let diff : Array[String] = []
            let mut mp = root
            while mp != glb {
              match mp {
                MPdot(mp1, l) => {
                  diff.push(l)
                  mp = mp1
                }
                MPfile(_) | MPbound(_) => abort("Deltamap.reroot: not a prefix")
              }
            }
            let mut data2 = data
            for i = diff.length() - 1; i >= 0; i = i - 1 {
              data2 = MPdot(data2, diff[i])
            }
            mm2 = mm2.insert(root, MPequiv(data2))
          }
        }
      }
  }
  let filter_kn = (kn : KerName) => mp_in_mp(root, kn.modpath)
  {
    kmap: self.kmap.filter((kn, _) => filter_kn(kn)),
    imap: self.imap.filter((kn, _) => filter_kn(kn)),
    mmap: mm2,
    root,
  }
}

///|
/// Mod_subst.forget_inline_delta_resolver
pub fn forget_inline_delta_resolver(reso : DeltaResolver) -> DeltaResolver {
  reso.forget_inline()
}

///|
/// Mod_subst.of_body_delta_resolver
pub fn of_body_delta_resolver(reso : DeltaResolver) -> DeltaResolver {
  reso.forget_inline()
}

///|
/// Mod_subst.empty_delta_resolver
pub fn empty_delta_resolver(mp : ModPath) -> DeltaResolver {
  DeltaResolver::empty(mp)
}

///|
/// Mod_subst.has_root_delta_resolver
pub fn has_root_delta_resolver(mp : ModPath, reso : DeltaResolver) -> Bool {
  mp == reso.root
}

///|
/// Mod_subst.upcast_delta_resolver (Deltamap.upcast): assuming
/// [mp ⊆ root(reso)], see [reso] as a resolver with root [mp].
pub fn upcast_delta_resolver(
  mp : ModPath,
  reso : DeltaResolver,
) -> DeltaResolver {
  guard mp_in_mp(mp, reso.root) else { abort("upcast_delta_resolver") }
  { ..reso, root: mp, }
}

///|
/// Mod_subst.add_kn_delta_resolver
pub fn add_kn_delta_resolver(
  kn : KerName,
  kn2 : KerName,
  reso : DeltaResolver,
) -> DeltaResolver {
  guard kn.label == kn2.label else {
    abort("add_kn_delta_resolver: labels differ")
  }
  reso.add_kn(kn, kn2)
}

///|
/// Mod_subst.add_mp_delta_resolver
pub fn add_mp_delta_resolver(
  mp1 : ModPath,
  mp2 : ModPath,
  reso : DeltaResolver,
) -> DeltaResolver {
  guard mp1 != mp2 else { abort("add_mp_delta_resolver: equal paths") }
  reso.add_mp_hint(mp1, MPequiv(mp2))
}

///|
/// Mod_subst.lift_mp_delta_resolver
pub fn lift_mp_delta_resolver(
  mp : ModPath,
  reso : DeltaResolver,
) -> DeltaResolver {
  reso.add_mp_hint(mp, MPlift)
}

///|
fn find_prefix_opt(resolve : DeltaResolver, mp : ModPath) -> ModPath? {
  match resolve.find_mp_opt(mp) {
    Some(MPequiv(mp2)) => Some(mp2)
    Some(MPlift) => None
    None =>
      match mp {
        MPdot(mp1, l) =>
          match find_prefix_opt(resolve, mp1) {
            Some(mp1_) => Some(MPdot(mp1_, l))
            None => None
          }
        MPfile(_) | MPbound(_) => None
      }
  }
}

///|
/// Mod_subst.mp_of_delta
pub fn mp_of_delta(resolve : DeltaResolver, mp : ModPath) -> ModPath {
  match find_prefix_opt(resolve, mp) {
    Some(mp2) => mp2
    None => mp
  }
}

///|
/// Mod_subst.mp_is_alias
pub fn mp_is_alias(resolve : DeltaResolver, mp : ModPath) -> Bool {
  mp != mp_of_delta(resolve, mp)
}

///|
fn kn_of_delta_opt(resolve : DeltaResolver, kn : KerName) -> KerName? {
  let answer = (kn2 : KerName) => if physical_equal(kn, kn2) || kn == kn2 {
    None
  } else {
    Some(kn2)
  }
  match resolve.find_kn_opt(kn) {
    Some(kn1) => answer(kn1)
    None =>
      match find_prefix_opt(resolve, kn.modpath) {
        Some(mp2) => answer(KerName::make(mp2, kn.label))
        None => None
      }
  }
}

///|
/// Mod_subst.kn_of_delta
pub fn kn_of_delta(resolve : DeltaResolver, kn : KerName) -> KerName {
  match kn_of_delta_opt(resolve, kn) {
    Some(kn2) => kn2
    None => kn
  }
}

///|
/// Mod_subst.add_inline_body_delta_resolver
pub fn add_inline_body_delta_resolver(
  kn : KerName,
  c : UnivAbstracted[Constr],
  resolve : DeltaResolver,
) -> DeltaResolver {
  guard resolve.find_inl_opt(kn) is None else {
    abort("add_inline_body_delta_resolver: already inlined")
  }
  resolve.add_inl(kn, c)
}

///|
/// Mod_subst.constant_of_delta_kn: the (canonical) constant of [kn].
pub fn constant_of_delta_kn(resolve : DeltaResolver, kn : KerName) -> Constant {
  kn_of_delta(resolve, kn)
}

///|
/// Mod_subst.mind_of_delta_kn: the (canonical) inductive block of [kn].
pub fn mind_of_delta_kn(resolve : DeltaResolver, kn : KerName) -> MutInd {
  kn_of_delta(resolve, kn)
}

///|
/// Mod_subst.fold_inline_body_delta_resolver
pub fn[B] fold_inline_body_delta_resolver(
  f : (KerName, UnivAbstracted[Constr], B) -> B raise?,
  resolver : DeltaResolver,
  accu : B,
) -> B raise? {
  resolver.imap.fold(init=accu, (acc, kn, c) => f(kn, c, acc))
}

///|
fn search_delta_inline(
  resolve : DeltaResolver,
  kn : KerName,
) -> UnivAbstracted[Constr]? {
  resolve.find_inl_opt(kn)
}

// ---------------------------------------------------------------------------
// Substitutions

///|
/// Mod_subst.substitution (Umap.t): a map from module paths (including bound
/// module paths) to resolvers whose root is the image of the key.
#derive(Eq, Debug)
pub(all) struct Substitution {
  umap : @sorted_map.SortedMap[ModPath, DeltaResolver]
}

///|
/// Mod_subst.empty_subst
pub let empty_subst : Substitution = { umap: @sorted_map.SortedMap::empty(), }

///|
/// Mod_subst.is_empty_subst
pub fn is_empty_subst(subst : Substitution) -> Bool {
  subst.umap.is_empty()
}

///|
fn umap_add_mp(
  mp : ModPath,
  reso : DeltaResolver,
  subst : Substitution,
) -> Substitution {
  { umap: subst.umap.insert(mp, reso), }
}

///|
/// Umap.join: the bindings of [s1] added to (and overriding) [s2].
fn umap_join(s1 : Substitution, s2 : Substitution) -> Substitution {
  s1.umap.fold(init=s2, (acc, mp, r) => umap_add_mp(mp, r, acc))
}

///|
/// Mod_subst.add_mbid
pub fn add_mbid(
  mbid : MBId,
  mp : ModPath,
  resolve : DeltaResolver,
  s : Substitution,
) -> Substitution {
  guard mp == resolve.root else { abort("add_mbid: root mismatch") }
  umap_add_mp(mp_bound(mbid), resolve, s)
}

///|
/// Mod_subst.add_mp
pub fn add_mp(
  mp1 : ModPath,
  mp2 : ModPath,
  resolve : DeltaResolver,
  s : Substitution,
) -> Substitution {
  guard mp2 == resolve.root else { abort("add_mp: root mismatch") }
  umap_add_mp(mp1, resolve, s)
}

///|
/// Mod_subst.map_mbid
pub fn map_mbid(
  mbid : MBId,
  mp : ModPath,
  resolve : DeltaResolver,
) -> Substitution {
  add_mbid(mbid, mp, resolve, empty_subst)
}

///|
/// Mod_subst.map_mp
pub fn map_mp(
  mp1 : ModPath,
  mp2 : ModPath,
  resolve : DeltaResolver,
) -> Substitution {
  add_mp(mp1, mp2, resolve, empty_subst)
}

///|
fn mp_hint_to_string(h : MpHint) -> String {
  match h {
    MPequiv(mp) => mp.to_string()
    MPlift => "<lift>"
  }
}

///|
/// Mod_subst.debug_string_of_delta
pub fn debug_string_of_delta(resolve : DeltaResolver) -> String {
  let l = resolve.fold(
    (mp, h, l : @list.List[String]) => {
      l.prepend(mp.to_string() + " => " + mp_hint_to_string(h))
    },
    (kn, kn2, l) => {
      l.prepend(kn.to_string() + " => equiv(" + kn2.to_string() + ")")
    },
    (kn, _, l) => l.prepend(kn.to_string() + " => inline(_)"),
    @list.List([]),
  )
  let a = l.to_array()
  a.rev_in_place()
  a.join(", ")
}

///|
/// Mod_subst.debug_pr_delta: prints the statements of a resolver, the
/// inlined bodies with [pr].
pub fn debug_pr_delta(
  pr : (UnivAbstracted[Constr]) -> @lib.Pp raise?,
  resolve : DeltaResolver,
) -> @lib.Pp raise? {
  // [Deltamap.fold]: inlining data first, then kernames, then modpaths;
  // each item is prepended
  let mut l : @list.List[@lib.Pp] = @list.List([])
  for kn, inl in resolve.imap {
    let pinl = @lib.str("inline(") + pr(inl) + @lib.str(")")
    l = l.prepend(@lib.hov(2, kn.print() + @lib.str(" =>") + @lib.spc() + pinl))
  }
  for kn, kn2 in resolve.kmap {
    l = l.prepend(
      @lib.hov(
        2,
        kn.print() +
        @lib.str(" =>") +
        @lib.spc() +
        @lib.str("equiv(") +
        kn2.print() +
        @lib.str(")"),
      ),
    )
  }
  for mp, hint in resolve.mmap {
    let ph = match hint {
      MPequiv(mp) => mp.print()
      MPlift => @lib.str("<lift>")
    }
    l = l.prepend(@lib.hov(2, mp.print() + @lib.str(" =>") + @lib.spc() + ph))
  }
  @lib.v(0, @lib.prlist_with_sep(@lib.pr_comma, p => p, l.rev()))
}

///|
/// Mod_subst.debug_string_of_subst
pub fn debug_string_of_subst(subst : Substitution) -> String {
  let l : Array[String] = []
  for mp, reso in subst.umap {
    l.push(
      mp.to_string() +
      "|->" +
      reso.root.to_string() +
      "[" +
      debug_string_of_delta(reso) +
      "]",
    )
  }
  l.rev_in_place()
  "{" + l.join("; ") + "}"
}

///|
fn subst_mp_opt(
  subst : Substitution,
  mp : ModPath,
) -> (ModPath, DeltaResolver)? {
  match subst.umap.get(mp) {
    Some(r) => Some((r.root, r))
    None =>
      match mp {
        MPfile(_) | MPbound(_) => None
        MPdot(mp1, l) =>
          match subst_mp_opt(subst, mp1) {
            Some((mp1_, resolve)) => Some((MPdot(mp1_, l), resolve))
            None => None
          }
      }
  }
}

///|
/// Mod_subst.subst_mp
pub fn subst_mp(subst : Substitution, mp : ModPath) -> ModPath {
  match subst_mp_opt(subst, mp) {
    None => mp
    Some((mp2, _)) => mp2
  }
}

///|
/// Substituting the target of an equivalence; the image may be a constant
/// that [subst] inlines, in which case the inlining data is carried along.
fn subst_kn_inline(
  subst : Substitution,
  kn : KerName,
) -> (KerName, UnivAbstracted[Constr]?) {
  match subst_mp_opt(subst, kn.modpath) {
    None => (kn, None)
    Some((mp2, resolve)) => {
      let kn2 = KerName::make(mp2, kn.label)
      (kn_of_delta(resolve, kn2), resolve.find_inl_opt(kn2))
    }
  }
}

///|
/// Same as [subst_kn_inline] but drops the inlining payload.
fn subst_kn_delta(subst : Substitution, kn : KerName) -> KerName {
  match subst_mp_opt(subst, kn.modpath) {
    Some((mp2, resolve)) => kn_of_delta(resolve, KerName::make(mp2, kn.label))
    None => kn
  }
}

///|
/// Mod_subst.subst_kn
pub fn subst_kn(subst : Substitution, kn : KerName) -> KerName {
  match subst_mp_opt(subst, kn.modpath) {
    Some((mp2, _)) => KerName::make(mp2, kn.label)
    None => kn
  }
}

///|
/// Mod_subst.subst_mind: substitute the module path, then take the
/// canonical name given by the resolver of the substitution.
pub fn subst_mind(subst : Substitution, mind : MutInd) -> MutInd {
  subst_kn_delta(subst, mind)
}

///|
/// Mod_subst.subst_ind
pub fn subst_ind(subst : Substitution, ind : Inductive) -> Inductive {
  let mind = subst_mind(subst, ind.mind)
  if physical_equal(mind, ind.mind) || mind == ind.mind {
    ind
  } else {
    { mind, idx: ind.idx, }
  }
}

///|
/// Mod_subst.subst_constructor
pub fn subst_constructor(subst : Substitution, c : Constructor) -> Constructor {
  let ind = subst_ind(subst, c.ind)
  if physical_equal(ind, c.ind) || ind == c.ind {
    c
  } else {
    { ind, idx: c.idx, }
  }
}

///|
/// Mod_subst.subst_pind
pub fn subst_pind(
  subst : Substitution,
  pind : (Inductive, Instance),
) -> (Inductive, Instance) {
  (subst_ind(subst, pind.0), pind.1)
}

///|
/// Mod_subst.subst_con0: [None] stands for the OCaml [No_subst] exception.
fn subst_con0(
  subst : Substitution,
  cst : Constant,
) -> (Constant, UnivAbstracted[Constr]?)? {
  match subst_mp_opt(subst, cst.modpath) {
    None => None
    Some((mp2, resolve)) => {
      let knu = KerName::make(mp2, cst.label)
      Some((kn_of_delta(resolve, knu), search_delta_inline(resolve, knu)))
    }
  }
}

///|
/// Mod_subst.subst_con
pub fn subst_con(
  subst : Substitution,
  cst : Constant,
) -> (Constant, UnivAbstracted[Constr]?) {
  match subst_con0(subst, cst) {
    Some(r) => r
    None => (cst, None)
  }
}

///|
/// Mod_subst.subst_pcon
pub fn subst_pcon(
  subst : Substitution,
  pcon : (Constant, Instance),
) -> (Constant, Instance) {
  match subst_con0(subst, pcon.0) {
    Some((con, _)) => (con, pcon.1)
    None => pcon
  }
}

///|
/// Mod_subst.subst_constant
pub fn subst_constant(subst : Substitution, con : Constant) -> Constant {
  match subst_con0(subst, con) {
    Some((con2, _)) => con2
    None => con
  }
}

///|
/// Mod_subst.subst_proj_repr
pub fn subst_proj_repr(subst : Substitution, p : ProjRepr) -> ProjRepr {
  let ind = subst_ind(subst, p.ind)
  if physical_equal(ind, p.ind) || ind == p.ind {
    p
  } else {
    { ..p, ind, }
  }
}

///|
/// Mod_subst.subst_proj
pub fn subst_proj(subst : Substitution, p : Projection) -> Projection {
  let repr = subst_proj_repr(subst, p.repr)
  if physical_equal(repr, p.repr) || repr == p.repr {
    p
  } else {
    { ..p, repr, }
  }
}

///|
/// Mod_subst.subst_retro_action
pub fn subst_retro_action(
  subst : Substitution,
  action : RetroAction,
) -> RetroAction {
  match action {
    Register_ind(prim, ind) => {
      let ind2 = subst_ind(subst, ind)
      if physical_equal(ind, ind2) || ind == ind2 {
        action
      } else {
        Register_ind(prim, ind2)
      }
    }
    Register_type(prim, c) => {
      let c2 = subst_constant(subst, c)
      if physical_equal(c, c2) || c == c2 {
        action
      } else {
        Register_type(prim, c2)
      }
    }
  }
}

///|
/// Mod_subst.map_kn: [f] maps inductive blocks, [fc] maps constants
/// ([None] = no substitution, the OCaml [No_subst]).
fn map_kn(
  f : (MutInd) -> MutInd,
  fc : (Constant, Instance) -> Constr?,
  c : Constr,
) -> Constr {
  let func = (c : Constr) => map_kn(f, fc, c)
  match c {
    Const(kn, u) =>
      match fc(kn, u) {
        Some(c2) => c2
        None => c
      }
    Proj(p, r, t) => {
      let mind = f(p.repr.ind.mind)
      let p2 = if physical_equal(mind, p.repr.ind.mind) || mind == p.repr.ind.mind {
        p
      } else {
        { ..p, repr: { ..p.repr, ind: { ..p.repr.ind, mind, }, }, }
      }
      let t2 = func(t)
      if physical_equal(p2, p) && physical_equal(t2, t) {
        c
      } else {
        Proj(p2, r, t2)
      }
    }
    Ind(ind, u) => {
      let kn2 = f(ind.mind)
      if physical_equal(kn2, ind.mind) || kn2 == ind.mind {
        c
      } else {
        Ind({ ..ind, mind: kn2, }, u)
      }
    }
    Construct(cstr, u) => {
      let kn2 = f(cstr.ind.mind)
      if physical_equal(kn2, cstr.ind.mind) || kn2 == cstr.ind.mind {
        c
      } else {
        Construct({ ..cstr, ind: { ..cstr.ind, mind: kn2, }, }, u)
      }
    }
    Case(ci, _, _, _, _, _, _) => {
      let kn2 = f(ci.ind.mind)
      let c2 = map_constr(func, c)
      if physical_equal(kn2, ci.ind.mind) || kn2 == ci.ind.mind {
        c2
      } else {
        match c2 {
          Case(ci, u, pms, p, iv, ct, l) =>
            Case({ ..ci, ind: { ..ci.ind, mind: kn2, }, }, u, pms, p, iv, ct, l)
          _ => abort("map_kn")
        }
      }
    }
    _ => map_constr(func, c)
  }
}

///|
/// Mod_subst.subst_mps: perform [subst] on all kernel names of [c],
/// inlining constants whose inlining payload is recorded in [subst].
pub fn subst_mps(subst : Substitution, c : Constr) -> Constr {
  if is_empty_subst(subst) {
    return c
  }
  let subst_pcon_term = (con : Constant, u : Instance) => {
    match subst_con0(subst, con) {
      None => None
      Some((con2, None)) => Some(Const(con2, u))
      Some((_, Some(t))) => Some(univ_instantiate_constr(u, t))
    }
  }
  map_kn(mind => subst_mind(subst, mind), subst_pcon_term, c)
}

///|
priv enum SubstMpsAcc {
  SMConst(Constant, Instance)
  SMTerm(Constr)
}

///|
fn subst_mps_aux(subst : Substitution, x : SubstMpsAcc) -> SubstMpsAcc {
  match x {
    SMConst(con, u) =>
      match subst_con0(subst, con) {
        Some((con2, None)) => SMConst(con2, u)
        Some((_, Some(t))) => SMTerm(univ_instantiate_constr(u, t))
        None => SMConst(con, u)
      }
    SMTerm(t) => SMTerm(subst_mps(subst, t))
  }
}

///|
/// Mod_subst.subst_mps_list: [subst_mps] with the substitutions of [substs]
/// applied from the last one to the first one (List.fold_right).
pub fn subst_mps_list(substs : Array[Substitution], c : Constr) -> Constr {
  if substs.iter().all(is_empty_subst) {
    return c
  }
  let cache_const : Map[KerName, KerName] = Map([])
  let cache_ind : Map[KerName, KerName] = Map([])
  let subst_const = (con : Constant, u : Instance) => {
    match cache_const.get(con) {
      Some(ans) =>
        if physical_equal(ans, con) || ans == con {
          None
        } else {
          Some(Const(ans, u))
        }
      None => {
        let mut ans = SMConst(con, u)
        for i = substs.length() - 1; i >= 0; i = i - 1 {
          ans = subst_mps_aux(substs[i], ans)
        }
        match ans {
          SMConst(con2, u2) => {
            cache_const.set(con, con2)
            if physical_equal(con2, con) || con2 == con {
              None
            } else {
              Some(Const(con2, u2))
            }
          }
          SMTerm(t) => Some(t)
        }
      }
    }
  }
  let subst_mind_ = (ind : MutInd) => {
    match cache_ind.get(ind) {
      Some(ans) => ans
      None => {
        let mut ans = ind
        for i = substs.length() - 1; i >= 0; i = i - 1 {
          ans = subst_mind(substs[i], ans)
        }
        cache_ind.set(ind, ans)
        ans
      }
    }
  }
  map_kn(subst_mind_, subst_const, c)
}

///|
fn replace_mp_in_mp(mpfrom : ModPath, mpto : ModPath, mp : ModPath) -> ModPath {
  if physical_equal(mp, mpfrom) || mp == mpfrom {
    mpto
  } else {
    match mp {
      MPdot(mp1, l) => {
        let mp1_ = replace_mp_in_mp(mpfrom, mpto, mp1)
        if physical_equal(mp1, mp1_) {
          mp
        } else {
          MPdot(mp1_, l)
        }
      }
      _ => mp
    }
  }
}

///|
/// Mod_subst.replace_mp_in_kn
pub fn replace_mp_in_kn(
  mpfrom : ModPath,
  mpto : ModPath,
  kn : KerName,
) -> KerName {
  let mp2 = replace_mp_in_mp(mpfrom, mpto, kn.modpath)
  if physical_equal(mp2, kn.modpath) {
    kn
  } else {
    KerName::make(mp2, kn.label)
  }
}

///|
/// The names of [resolver] living under [mp], without inlining data.
fn subset_prefixed_by(mp : ModPath, resolver : DeltaResolver) -> DeltaResolver {
  resolver.fold(
    (mkey, mequ, rslv : DeltaResolver) => {
      if mp_in_mp(mp, mkey) {
        rslv.add_mp_hint(mkey, mequ)
      } else {
        rslv
      }
    },
    (kn, kn2, rslv) => {
      if mp_in_mp(mp, kn.modpath) {
        rslv.add_kn(kn, kn2)
      } else {
        rslv
      }
    },
    (_, _, rslv) => rslv,
    empty_delta_resolver(mp),
  )
}

///|
/// Mod_subst.subst_dom_delta_resolver: substitute the root of [resolver]
/// from [mp_from] to [mp_to] (α-equivalence).
pub fn subst_dom_delta_resolver(
  mp_from : ModPath,
  mp_to : ModPath,
  resolver : DeltaResolver,
) -> DeltaResolver {
  guard mp_from == resolver.root else {
    abort("subst_dom_delta_resolver: root mismatch")
  }
  let subst = map_mp(mp_from, mp_to, empty_delta_resolver(mp_to))
  let root = subst_mp(subst, resolver.root)
  resolver.fold(
    (mkey, hint, rslv : DeltaResolver) => {
      rslv.add_mp_hint(subst_mp(subst, mkey), hint)
    },
    (kkey, kequ, rslv) => rslv.add_kn(subst_kn(subst, kkey), kequ),
    (kkey, inl, rslv) => rslv.add_inl(subst_kn(subst, kkey), inl),
    empty_delta_resolver(root),
  )
}

///|
fn subst_mp_delta(
  subst : Substitution,
  mp : ModPath,
  mkey : ModPath,
) -> (DeltaResolver, ModPath) {
  match subst_mp_opt(subst, mp) {
    None => (empty_delta_resolver(mp), mp)
    Some((mp2, resolve)) => {
      // root(resolve) ⊆ mp2
      let mp1 = mp_of_delta(resolve, mp2)
      let resolve1 = subset_prefixed_by(mp1, resolve)
      let reso = subst_dom_delta_resolver(mp1, mkey, resolve1)
      let reso = if physical_equal(mp1, mp2) || mp1 == mp2 {
        reso
      } else {
        // [mp1] is the canonical form of [mp2]: transfer the equivalences
        // recorded under [mp2] to [mkey] as well.
        let subst2 = map_mp(mp2, mkey, empty_delta_resolver(mkey))
        resolve.kmap.fold(init=reso, (accu, kn, kn2) => {
          if mp_in_mp(mp2, kn.modpath) {
            accu.add_kn(subst_kn(subst2, kn), kn2)
          } else {
            accu
          }
        })
      }
      (reso, mp1)
    }
  }
}

///|
fn gen_subst_delta_resolver(
  keep_inline : Bool,
  dom : Bool,
  subst : Substitution,
  resolver : DeltaResolver,
) -> DeltaResolver {
  let mp_apply_subst = (mkey : ModPath, hint : MpHint, rslv : DeltaResolver) => {
    let mkey2 = if dom { subst_mp(subst, mkey) } else { mkey }
    match hint {
      MPlift => rslv.add_mp_hint(mkey2, MPlift)
      MPequiv(mequ) => {
        let (rslv2, mequ2) = subst_mp_delta(subst, mequ, mkey2)
        rslv2.join(rslv.add_mp_hint(mkey2, MPequiv(mequ2)))
      }
    }
  }
  let kn_apply_subst = (kkey : KerName, kequ : KerName, rslv : DeltaResolver) => {
    let kkey2 = if dom { subst_kn(subst, kkey) } else { kkey }
    if !keep_inline {
      rslv.add_kn(kkey2, subst_kn_delta(subst, kequ))
    } else {
      let (kequ2, inl) = subst_kn_inline(subst, kequ)
      let rslv = rslv.add_kn(kkey2, kequ2)
      match inl {
        None => rslv
        Some(inl) =>
          // inlining is preserved regardless of the fold order
          if resolver.find_inl_opt(kkey) is None {
            rslv.add_inl(kkey2, inl)
          } else {
            rslv
          }
      }
    }
  }
  let inl_apply_subst = (
    kkey : KerName,
    inl : UnivAbstracted[Constr],
    rslv : DeltaResolver,
  ) => {
    let kkey2 = if dom { subst_kn(subst, kkey) } else { kkey }
    rslv.add_inl(kkey2, inl.map(t => subst_mps(subst, t)))
  }
  let root = if dom { subst_mp(subst, resolver.root) } else { resolver.root }
  resolver.fold(
    mp_apply_subst,
    kn_apply_subst,
    inl_apply_subst,
    empty_delta_resolver(root),
  )
}

///|
/// Mod_subst.subst_codom_delta_resolver
pub fn subst_codom_delta_resolver(
  subst : Substitution,
  reso : DeltaResolver,
) -> DeltaResolver {
  gen_subst_delta_resolver(false, false, subst, reso)
}

///|
/// Mod_subst.subst_dom_codom_delta_resolver
pub fn subst_dom_codom_delta_resolver(
  subst : Substitution,
  reso : DeltaResolver,
) -> DeltaResolver {
  gen_subst_delta_resolver(false, true, subst, reso)
}

///|
fn subst_codom_delta_resolver_subst(
  subst : Substitution,
  reso : DeltaResolver,
) -> DeltaResolver {
  gen_subst_delta_resolver(true, false, subst, reso)
}

///|
fn subst_dom_codom_delta_resolver_subst(
  subst : Substitution,
  reso : DeltaResolver,
) -> DeltaResolver {
  gen_subst_delta_resolver(true, true, subst, reso)
}

///|
fn update_delta_resolver(
  resolver1 : DeltaResolver,
  resolver2 : DeltaResolver,
) -> DeltaResolver {
  resolver1.fold(
    (mkey, hint, rslv : DeltaResolver) => {
      match hint {
        MPlift => rslv.add_mp_hint(mkey, MPlift)
        MPequiv(mequ) =>
          rslv.add_mp_hint(mkey, MPequiv(mp_of_delta(resolver2, mequ)))
      }
    },
    (kkey, kequ, rslv) => rslv.add_kn(kkey, kn_of_delta(resolver2, kequ)),
    (kkey, inl, rslv) => rslv.add_inl(kkey, inl),
    resolver2,
  )
}

///|
/// Mod_subst.add_delta_resolver: merge two renamings, assuming
/// root(reso2) ⊆ root(reso1). The root of the result is root(reso2).
pub fn add_delta_resolver(
  resolver1 : DeltaResolver,
  resolver2 : DeltaResolver,
) -> DeltaResolver {
  guard mp_in_mp(resolver2.root, resolver1.root) else {
    abort(
      "Incompatible resolver roots: \{resolver2.root.to_string()} is not a subpath of \{resolver1.root.to_string()}",
    )
  }
  update_delta_resolver(resolver1, resolver2)
}

///|
fn substitution_prefixed_by(
  k : ModPath,
  mp : ModPath,
  subst : Substitution,
) -> Substitution {
  subst.umap.fold(init=empty_subst, (acc, kmp, reso) => {
    if mp_in_mp(mp, kmp) && mp != kmp {
      umap_add_mp(replace_mp_in_mp(mp, k, kmp), reso, acc)
    } else {
      acc
    }
  })
}

///|
/// Mod_subst.join: sequential composition,
/// [subst_mps (join s1 s2) t = subst_mps s2 (subst_mps s1 t)].
pub fn join(subst1 : Substitution, subst2 : Substitution) -> Substitution {
  let apply_subst = (res : Substitution, mpk : ModPath, resolve : DeltaResolver) => {
    let mp = resolve.root
    let (mp2, resolve2) = match subst_mp_opt(subst2, mp) {
      None => (mp, subst_codom_delta_resolver_subst(subst2, resolve))
      Some((mp2, resolve2)) => {
        let r = add_delta_resolver(
          subst_dom_codom_delta_resolver_subst(subst2, resolve),
          resolve2,
        )
        (mp2, r.reroot(mp2))
      }
    }
    let prefixed_subst = substitution_prefixed_by(mpk, mp2, subst2)
    umap_join(prefixed_subst, umap_add_mp(mpk, resolve2, res))
  }
  let subst = subst1.umap.fold(init=empty_subst, apply_subst)
  subst2.umap.fold(init=subst, (accu, mp, delta) => {
    match subst_mp_opt(subst1, mp) {
      None => umap_add_mp(mp, delta, accu)
      Some(_) => accu // [mp] was already mapped away by [subst1]
    }
  })
}

///|
/// Mod_subst.subst_mind on an explicit (user, canonical) pair of names, as
/// in OCaml ([subst_dual_mp]); returns the substituted (user, canonical)
/// pair. Used where the kernel still needs to distinguish both names (e.g.
/// alias checks in subtyping.mbt).
pub fn subst_mind_pair(
  subst : Substitution,
  user : KerName,
  canonical : KerName,
) -> (KerName, KerName) {
  let o1 = subst_mp_opt(subst, user.modpath)
  let o2 = if physical_equal(user.modpath, canonical.modpath) ||
    user.modpath == canonical.modpath {
    o1
  } else {
    subst_mp_opt(subst, canonical.modpath)
  }
  let (mpu, mpc, resolve, is_user) = match (o1, o2) {
    (None, None) => return (user, canonical)
    (Some((mpu, r)), None) => (mpu, canonical.modpath, r, true)
    (None, Some((mpc, r))) => (user.modpath, mpc, r, false)
    (Some((mpu, _)), Some((mpc, r))) => (mpu, mpc, r, false)
  }
  let knu = KerName::make(mpu, user.label)
  let knc = KerName::make(mpc, user.label)
  let knc2 = match kn_of_delta_opt(resolve, if is_user { knu } else { knc }) {
    Some(kn) => kn
    None => knc
  }
  (knu, knc2)
}
