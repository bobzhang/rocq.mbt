// Port of pretyping/unification.ml (part 1): the meta machinery ([Meta]),
// the unification flags, and the helpers of the first-order unification
// algorithm. The core algorithm [unify_0_with_initial_metas] is in
// unification_part2.mbt; merging, [w_unify], abstraction and subterm
// unification are in unification_part3.mbt.
//
// Deviations:
// * [Metaset] is [@sorted_set.SortedSet[Int]]; [Metamap] is
//   [@sorted_map.SortedMap[Int, _]]. ['a freelisted] is [Freelisted[A]].
// * The module [Meta] is the struct [Meta] (wrapping the map of clausal
//   bindings, [Meta.t]); its functions are [Meta::...] functions/methods.
//   [Meta.fold f map accu] is [map.fold(f, accu)].
// * [Meta.meta_opt_fvalue] (and the private [meta_value], [meta_ftype])
//   return an option where OCaml raises [Not_found] on an undeclared meta
//   ([meta_ftype] is exported with type [Freelisted[Constr]?]). Where OCaml
//   lets that [Not_found] escape (an undeclared meta in
//   [pose_all_metas_as_evars] and [w_merge], [Metamap.modify] in
//   [meta_assign] / [meta_reassign]), [@library.NotFound] is raised.
// * Anomalies ([meta_type] of an unknown meta, [meta_assign] of a defined
//   meta, [meta_reassign] of an undefined meta, [assert false]) are
//   [abort]s.
// * [unification.ml]'s [is_evar_allowed] is [unif_is_evar_allowed];
//   [error_cannot_unify_local] (on pairs) is [unif_error_cannot_unify_local];
//   [unfold_projection_under_eta], [pr_cs_constr], [pr_cs_field] and the
//   debug printers get the prefix [unif_] (they clash with evarconv.ml).
//   All other private helpers also carry the prefix [unif_] (or [u0_] for the
//   inner functions of [unify_0_with_initial_metas]).
// * The option "Keyed Unification" is a [Ref[Bool]] registered in [fn init]
//   (a failure to declare it is an [abort]).
// * The internal exception [Occur] is the private suberror [UnifOccur];
//   [Not_found] of [subst_defined_metas_evars] is [UnifSubstNotFound]; the
//   local exception [NotUnifiable] of [make_pattern_test] is
//   [UnifNotUnifiable].
// * The inner functions of [unify_0_with_initial_metas] (which are mutually
//   recursive and close over [env], [flags], [m], [n]) are top-level
//   functions [u0_*] taking a [U0Ctx] holding those values. Optional
//   arguments [?nargs], [?orig], [?reduced], [?only], [?conv] are explicit.
// * [Hashtbl] tables of [AConstr] are core [Map]s; the cache of
//   [w_unify_to_subterm] (physical equality on hash-consed nodes) is keyed
//   by the unique node identifier [tuid]. In [AConstr.equal0] names are
//   compared with the derived structural equality instead of [UserOrd]
//   (only affects how much hash-consing shares). The hash of leaves is
//   [ConstrData.hash] as upstream (not the kernel's hash-consing hash
//   [Constr::hash], which aborts on evars).
// * Handlers of [PretypeError] (and of the other errors OCaml catches by
//   constructor: [Typing.recheck_against]'s [@kernel.TypeError], the
//   [NoOccurrenceFound] tests of subterm unification) look through
//   [@lib.LocatedError] ([@lib.Loc::strip]), since a location is attached
//   by wrapping; an unhandled error is re-raised with its location.
// * [set_occurrences_of_last_arg 0] ([List.tl []]) is an [abort].
// * [w_unify_to_subterm] (the variant taking an [AConstr] table) is the
//   private [unif_w_unify_to_subterm_table].
// * The public entry points with an optional [?metas] ([w_unify],
//   [w_unify_to_subterm], [w_unify_to_subterm_all], [w_unify_meta_types],
//   [w_coerce_to_type]) default it to [Meta::empty()]; the internal
//   [~metas] versions are private [unif_*] functions. [?where] is [where_?].
// * The phantom parameter of ['r abstraction_result] is dropped
//   ([AbstractionResult]); [exception PatternNotFound] is the suberror
//   [PatternNotFound].
// * The inner functions of [w_merge] ([w_merge_rec] and
//   [mimick_undefined_evar], mutually recursive) are top-level [wm_*]
//   functions taking a [WMCtx]; [Meta.meta_opt_fvalue0] of an undeclared
//   meta there raises [@library.NotFound] (uncaught in OCaml).
// * [make_pattern_test]'s [lazy] type is a memoising closure.

///|
/// [Metaset]
pub type Metaset = @sorted_set.SortedSet[Int32]

///|
/// ['a freelisted]
pub struct Freelisted[A] {
  rebus : A
  freemetas : @sorted_set.SortedSet[Int32]
}

///|
/// [metavars_of c]: the metas of [c] (no evar expansion).
pub fn metavars_of(c : @kernel.Constr) -> @sorted_set.SortedSet[Int32] {
  fn collrec(
    acc : @sorted_set.SortedSet[Int32],
    c : @kernel.Constr,
  ) -> @sorted_set.SortedSet[Int32] {
    match c {
      Meta(mv) => acc.insert(mv)
      // (not in upstream: deep applications by a loop)
      App(_) => @kernel.fold_app_spine(c => c, collrec, acc, c)
      _ => @kernel.fold_constr(collrec, acc, c)
    }
  }

  collrec(@sorted_set.SortedSet::empty(), c)
}

///|
fn unif_mk_freelisted(c : @kernel.Constr) -> Freelisted[@kernel.Constr] {
  { rebus: c, freemetas: metavars_of(c), }
}

///|
fn unif_map_fl(
  f : (@kernel.Constr) -> @kernel.Constr raise?,
  cfl : Freelisted[@kernel.Constr],
) -> Freelisted[@kernel.Constr] raise? {
  { ..cfl, rebus: f(cfl.rebus), }
}

///|
/// [instance_constraint]
#derive(Eq, Debug)
pub(all) enum InstanceConstraint {
  IsSuperType
  IsSubType
  Conv
}

///|
/// [instance_typing_status] (also [Meta.instance_typing_status])
#derive(Eq, Debug)
pub(all) enum InstanceTypingStatus {
  CoerceToType
  TypeNotProcessed
  TypeProcessed
}

///|
/// [instance_status]
pub type InstanceStatus = (InstanceConstraint, InstanceTypingStatus)

///|
/// [clbinding]: clausal bindings.
pub(all) enum Clbinding {
  Cltyp(@kernel.Name, Freelisted[@kernel.Constr])
  Clval(
    @kernel.Name,
    (Freelisted[@kernel.Constr], InstanceStatus),
    Freelisted[@kernel.Constr],
  )
}

///|
fn unif_map_clb(
  f : (@kernel.Constr) -> @kernel.Constr raise?,
  cl : Clbinding,
) -> Clbinding raise? {
  match cl {
    Cltyp(na, cfl) => Cltyp(na, unif_map_fl(f, cfl))
    Clval(na, (cfl1, pb), cfl2) =>
      Clval(na, (unif_map_fl(f, cfl1), pb), unif_map_fl(f, cfl2))
  }
}

///|
/// [clb_name]: the name of a defined meta is erased (but pretty-printed).
fn unif_clb_name(cl : Clbinding) -> (@kernel.Name, Bool) {
  match cl {
    Cltyp(na, _) => (na, false)
    Clval(na, _, _) => (na, true)
  }
}

///|
/// [Meta.t]: the clausal bindings of the metas. [shape] is the tree that
/// OCaml's [Map] would have, which decides the order of
/// [retract_coercible_metas].
pub struct Meta {
  map : @sorted_map.SortedMap[Int32, Clbinding]
  priv shape : MetaTree
}

///|
/// [Meta.empty]
pub fn Meta::empty() -> Meta {
  { map: @sorted_map.SortedMap::empty(), shape: Leaf, }
}

///|
/// [Meta.fold f map accu]
pub fn[A] Meta::fold(
  self : Meta,
  f : (Int32, A) -> A raise?,
  accu : A,
) -> A raise? {
  self.map.fold(init=accu, (accu, mv, _) => f(mv, accu))
}

///|
/// [Meta.map_metas f metas]
pub fn Meta::map_metas(
  f : (@kernel.Constr) -> @kernel.Constr raise?,
  metas : Meta,
) -> Meta raise? {
  { ..metas, map: metas.map.map((_, cl) => unif_map_clb(f, cl)), }
}

///|
fn Meta::meta_opt_fvalue0(
  self : Meta,
  mv : Int32,
) -> (Freelisted[@kernel.Constr], InstanceStatus)?? {
  match self.map.get(mv) {
    None => None
    Some(Clval(_, b, _)) => Some(Some(b))
    Some(Cltyp(_)) => Some(None)
  }
}

///|
/// [Meta.meta_opt_fvalue metas mv]: the value of [mv] if it is defined.
/// [None] when [mv] is not declared stands for [Not_found] (see the
/// header); use [meta_opt_fvalue] for the OCaml behaviour of a declared meta.
pub fn Meta::meta_opt_fvalue(
  self : Meta,
  mv : Int32,
) -> Freelisted[@kernel.Constr]? {
  match self.meta_opt_fvalue0(mv) {
    Some(Some((b, _))) => Some(b)
    _ => None
  }
}

///|
/// [Meta.meta_value metas mv]: [None] stands for [Not_found].
fn Meta::meta_value(self : Meta, mv : Int32) -> @kernel.Constr? {
  match self.meta_opt_fvalue(mv) {
    Some(body) => Some(body.rebus)
    None => None
  }
}

///|
/// [Meta.meta_ftype metas mv]: [None] stands for [Not_found].
pub fn Meta::meta_ftype(self : Meta, mv : Int32) -> Freelisted[@kernel.Constr]? {
  match self.map.get(mv) {
    Some(Cltyp(_, b)) => Some(b)
    Some(Clval(_, _, b)) => Some(b)
    None => None
  }
}

///|
/// [Meta.meta_handler metas]
fn Meta::meta_handler(self : Meta) -> MetaHandler {
  { meta_value: mv => self.meta_value(mv), }
}

///|
/// [Meta.meta_instance metas env sigma c]: [c] with the defined metas
/// substituted, strongly betaiota-normalised.
pub fn Meta::meta_instance(
  self : Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let metas = self.meta_handler()
  fn strongrec(t : @kernel.Constr) -> @kernel.Constr raise {
    // (not in upstream: deep applications by a loop)
    match @engine.kind(sigma, whd_betaiota(env, sigma, t, metas~)) {
      App(_) as tv =>
        @kernel.map_app_spine_if(
          tv,
          t => @engine.kind(sigma, whd_betaiota(env, sigma, t, metas~)),
          _ => true,
          strongrec,
          t => @engine.map_e(sigma, strongrec, t),
        )
      tv => @engine.map_e(sigma, strongrec, tv)
    }
  }

  strongrec(c)
}

///|
/// [Meta.meta_type metas env evd mv]
pub fn Meta::meta_type(
  self : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  mv : Int32,
) -> @kernel.Constr raise {
  let ty = match self.meta_ftype(mv) {
    Some(ty) => ty
    None => abort("anomaly: unknown meta ?" + @engine.string_of_meta(mv) + ".")
  }
  if ty.freemetas.is_empty() {
    ty.rebus
  } else {
    self.meta_instance(env, evd, ty.rebus)
  }
}

///|
/// [Meta.meta_declare mv v ?name metas]
pub fn Meta::meta_declare(
  mv : Int32,
  v : @kernel.Constr,
  name~ : @kernel.Name = Anonymous,
  metas : Meta,
) -> Meta {
  {
    map: metas.map.insert(mv, Cltyp(name, unif_mk_freelisted(v))),
    shape: metas.shape.add(mv),
  }
}

///|
/// [Meta.meta_name metas mv]: the name of a meta ([Anonymous] if unknown).
pub fn Meta::meta_name(self : Meta, mv : Int32) -> @kernel.Name {
  match self.map.get(mv) {
    Some(cl) => unif_clb_name(cl).0
    None => Anonymous
  }
}

///|
/// [Meta.evar_source_of_meta mv metas]
pub fn Meta::evar_source_of_meta(
  mv : Int32,
  metas : Meta,
) -> (@lib.Loc?, @engine.EvarKind) {
  match metas.meta_name(mv) {
    Anonymous => (None, GoalEvar)
    Name(id) => (None, VarInstance(id))
  }
}

///|
fn Meta::use_meta_source(
  metas : Meta,
  evd : @engine.EvarMap,
  mv : Int32,
  v : @kernel.Constr,
) -> @engine.EvarMap raise {
  match v {
    Evar(evk, _) =>
      match evd.find_undefined_opt(evk) {
        Some(evi) =>
          match @engine.evar_source(evi) {
            (None, GoalEvar) =>
              evd.update_source(evk, Meta::evar_source_of_meta(mv, metas))
            _ => evd
          }
        None => evd
      }
    _ => evd
  }
}

///|
fn Meta::meta_assign0(
  mv : Int32,
  vpb : (@kernel.Constr, InstanceStatus),
  metas : Meta,
  evd : @engine.EvarMap,
) -> (@engine.EvarMap, Meta) raise {
  let (v, pb) = vpb
  let cl = match metas.map.get(mv) {
    Some(Cltyp(na, ty)) => Clval(na, (unif_mk_freelisted(v), pb), ty)
    Some(_) => abort("anomaly (meta_assign): already defined.")
    None => raise @library.NotFound
  }
  let metas : Meta = { ..metas, map: metas.map.insert(mv, cl), }
  let evd = Meta::use_meta_source(metas, evd, mv, v)
  (evd, metas)
}

///|
/// [Meta.meta_assign mv (v, pb) metas evd]
pub fn Meta::meta_assign(
  mv : Int32,
  vpb : (@kernel.Constr, InstanceTypingStatus),
  metas : Meta,
  evd : @engine.EvarMap,
) -> (@engine.EvarMap, Meta) raise {
  let (v, pb) = vpb
  Meta::meta_assign0(mv, (v, (Conv, pb)), metas, evd)
}

///|
/// [Meta.meta_merge metas sigma]: [sigma] extended with the metas of [metas].
pub fn Meta::meta_merge(metas : Meta, sigma : Meta) -> Meta {
  {
    map: metas.map.fold(init=sigma.map, (acc, k, v) => acc.insert(k, v)),
    shape: metas.map.fold(init=sigma.shape, (acc, k, _) => acc.add(k)),
  }
}

///|
fn Meta::meta_reassign(
  mv : Int32,
  vpb : (@kernel.Constr, InstanceStatus),
  metas : Meta,
) -> Meta raise {
  let (v, pb) = vpb
  let cl = match metas.map.get(mv) {
    Some(Clval(na, _, ty)) => Clval(na, (unif_mk_freelisted(v), pb), ty)
    Some(_) => abort("anomaly (meta_reassign): not yet defined.")
    None => raise @library.NotFound
  }
  { ..metas, map: metas.map.insert(mv, cl), }
}

///|
fn Meta::map_metas_fvalue(
  f : (@kernel.Constr) -> @kernel.Constr,
  metas : Meta,
) -> Meta {
  {
    ..metas,
    map: metas.map.map((_, cl) => {
      match cl {
        Clval(id, (c, s), typ) =>
          Clval(id, (unif_mk_freelisted(f(c.rebus)), s), typ)
        x => x
      }
    }),
  }
}

///|
/// [metabinding]
pub type Metabinding = (Int32, @kernel.Constr, InstanceStatus)

///|
/// The keys of an OCaml [Map], with the shape of its tree.
priv enum MetaTree {
  Leaf
  Node(MetaTree, Int32, MetaTree, Int32)
}

///|
fn MetaTree::height(self : MetaTree) -> Int32 {
  match self {
    Leaf => 0
    Node(_, _, _, h) => h
  }
}

///|
fn MetaTree::create(l : MetaTree, x : Int32, r : MetaTree) -> MetaTree {
  let (hl, hr) = (l.height(), r.height())
  Node(l, x, r, if hl >= hr { hl + 1 } else { hr + 1 })
}

///|
/// OCaml's [Map.bal]
fn MetaTree::bal(l : MetaTree, x : Int32, r : MetaTree) -> MetaTree {
  let (hl, hr) = (l.height(), r.height())
  if hl > hr + 2 {
    guard! l is Node(ll, lv, lr, _)
    if ll.height() >= lr.height() {
      MetaTree::create(ll, lv, MetaTree::create(lr, x, r))
    } else {
      guard! lr is Node(lrl, lrv, lrr, _)
      MetaTree::create(
        MetaTree::create(ll, lv, lrl),
        lrv,
        MetaTree::create(lrr, x, r),
      )
    }
  } else if hr > hl + 2 {
    guard! r is Node(rl, rv, rr, _)
    if rr.height() >= rl.height() {
      MetaTree::create(MetaTree::create(l, x, rl), rv, rr)
    } else {
      guard! rl is Node(rll, rlv, rlr, _)
      MetaTree::create(
        MetaTree::create(l, x, rll),
        rlv,
        MetaTree::create(rlr, rv, rr),
      )
    }
  } else {
    MetaTree::create(l, x, r)
  }
}

///|
/// OCaml's [Map.add]
fn MetaTree::add(self : MetaTree, x : Int32) -> MetaTree {
  match self {
    Leaf => Node(Leaf, x, Leaf, 1)
    Node(l, v, r, _) =>
      if x == v {
        self
      } else if x < v {
        MetaTree::bal(l.add(x), v, r)
      } else {
        MetaTree::bal(l, v, r.add(x))
      }
  }
}

///|
/// The order in which upstream's [Metamap.Smart.mapi] visits the bindings
/// of a map: the left subtree, the right one, then the root.
fn MetaTree::smart_order(self : MetaTree) -> Array[Int32] {
  let res = []
  fn visit(t : MetaTree) -> Unit {
    if t is Node(l, x, r, _) {
      visit(l)
      visit(r)
      res.push(x)
    }
  }

  visit(self)
  res
}

///|
fn Meta::retract_coercible_metas(
  metas : Meta,
) -> (@list.List[Metabinding], Meta) {
  let mut mc : @list.List[Metabinding] = @list.List([])
  if !metas.map.iter().any(b => b.1 is Clval(_, (_, (Conv, CoerceToType)), _)) {
    return (mc, metas)
  }
  // The order matters: the first instance whose type is unified decides
  // where the coercions go (test-suite/bugs/bug_22723.v).
  for n in metas.shape.smart_order() {
    if metas.map.get(n) is Some(Clval(_, (b, (Conv, CoerceToType) as s), _)) {
      mc = mc.prepend((n, b.rebus, s))
    }
  }
  let map = metas.map.map((_, v) => {
    match v {
      Clval(na, (_, (Conv, CoerceToType)), typ) => Cltyp(na, typ)
      v => v
    }
  })
  (mc, { ..metas, map, })
}

///|
/// [Meta.pr_metaset]
pub fn Meta::pr_metaset(metas : @sorted_set.SortedSet[Int32]) -> @lib.Pp {
  @lib.str("[") +
  @lib.pr_sequence(@engine.pr_meta, @list.List(metas.to_array())) +
  @lib.str("]")
}

///|
fn unif_pr_instance_status(s : InstanceStatus) -> @lib.Pp {
  let (sc, typ) = s
  let p1 = match sc {
    IsSubType => @lib.str(" [or a subtype of it]")
    IsSuperType => @lib.str(" [or a supertype of it]")
    Conv => @lib.mt()
  }
  let p2 = match typ {
    CoerceToType => @lib.str(" [up to coercion]")
    TypeNotProcessed => @lib.mt()
    TypeProcessed => @lib.str(" [type is checked]")
  }
  p1 + p2
}

///|
/// [Meta.pr_metamap env sigma metas]
pub fn Meta::pr_metamap(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  metas : Meta,
) -> @lib.Pp {
  let print_constr = @engine.Internal::print_kconstr
  let pr_name = (na : @kernel.Name) => {
    match na {
      Name(id) => @lib.str("[") + @lib.str(id) + @lib.str("]")
      _ => @lib.mt()
    }
  }
  let pr_meta_binding = (b : (Int32, Clbinding)) => {
    match b {
      (mv, Cltyp(na, b)) =>
        @lib.hov(
          0,
          @engine.pr_meta(mv) +
          pr_name(na) +
          @lib.str(" : ") +
          print_constr(env, sigma, b.rebus) +
          @lib.fnl(),
        )
      (mv, Clval(na, (b, s), t)) =>
        @lib.hov(
          0,
          @engine.pr_meta(mv) +
          pr_name(na) +
          @lib.str(" := ") +
          print_constr(env, sigma, b.rebus) +
          @lib.str(" : ") +
          print_constr(env, sigma, t.rebus) +
          @lib.spc() +
          unif_pr_instance_status(s) +
          @lib.fnl(),
        )
    }
  }
  @lib.prlist(pr_meta_binding, @list.List(metas.map.to_array()))
}

///|
/// [subst0]
priv struct Subst0 {
  subst_sigma : @engine.EvarMap
  subst_metas : @list.List[Metabinding]
  subst_metam : Meta
  subst_evars : @list.List[
    ((@kernel.Env, Int32), (Int32, @clib.SList[@kernel.Constr]), @kernel.Constr),
  ]
}

///|
fn unif_push_sigma(sigma : @engine.EvarMap, s : Subst0) -> Subst0 {
  { ..s, subst_sigma: sigma, }
}

///|
fn unif_push_metas(
  sigma : @engine.EvarMap,
  m : Metabinding,
  s : Subst0,
) -> Subst0 {
  { ..s, subst_sigma: sigma, subst_metas: s.subst_metas.prepend(m), }
}

///|
fn unif_push_evars(
  sigma : @engine.EvarMap,
  e : (
    (@kernel.Env, Int32),
    (Int32, @clib.SList[@kernel.Constr]),
    @kernel.Constr,
  ),
  s : Subst0,
) -> Subst0 {
  { ..s, subst_sigma: sigma, subst_evars: s.subst_evars.prepend(e), }
}

///|
/// The value of the option "Keyed Unification".
let unif_keyed_unification : Ref[Bool] = { val: false, }

///|
/// [is_keyed_unification ()]
pub fn is_keyed_unification() -> Bool {
  unif_keyed_unification.val
}

///|
fn init_unification() -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Keyed", "Unification"],
    optread: () => unif_keyed_unification.val,
    optwrite: b => unif_keyed_unification.val = b,
  }) catch {
    e =>
      abort(
        "Unification: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// [debug_tactic_unification]
let unif_debug_tactic_unification : @lib.CDebugT = @lib.CDebug::create(
  name="tactic-unification",
) catch {
  _ => abort("CDebug.create tactic-unification")
}

///|
/// [debug_canonical_tactic_unification pp]
fn unif_debug_canonical_tactic_unification(
  pp : () -> @lib.Pp raise,
) -> Unit raise {
  debug_canonical_structures(() => {
    @lib.v(0, @lib.str("tactic-unification:") + @lib.fnl() + pp())
  })
}

///|
fn unif_pr_cs_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp {
  @lib.hov(1, @engine.Internal::print_constr_env(env, sigma, c))
}

///|
fn unif_pr_cs_field(label : String, pp : @lib.Pp) -> @lib.Pp {
  @lib.hov(2, @lib.str(label) + @lib.str(":") + @lib.spc() + pp)
}

///|
/// [exception Occur]
priv suberror UnifOccur

///|
/// [occur_meta_or_undefined_evar evd c] (no evar-insensitive API).
fn unif_occur_meta_or_undefined_evar(
  evd : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool {
  fn occrec(c : @kernel.Constr) -> Unit raise UnifOccur {
    match c {
      Meta(_) => raise UnifOccur
      Evar(ev, args) =>
        match evd.find_opt(ev) {
          // [Evd.find] raising [Not_found]: caught below as an occurrence
          None => raise UnifOccur
          Some(evi) =>
            match @engine.evar_body(evi) {
              EvarDefined(c) => {
                occrec(c)
                args.skip_iter(occrec)
              }
              EvarEmpty => raise UnifOccur
            }
        }
      // (not in upstream: deep applications by a loop)
      App(_) => @kernel.fold_app_spine(c => c, (_, c) => occrec(c), (), c)
      _ => @kernel.iter_constr(occrec, c)
    }
  }

  try {
    occrec(c)
    false
  } catch {
    UnifOccur => true
  }
}

///|
/// [whd_meta ~metas sigma c] (not recursive).
fn unif_whd_meta(
  metas : Meta,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match @engine.kind(sigma, c) {
    Meta(p) =>
      match metas.meta_value(p) {
        Some(v) => v
        None => c
      }
    _ => c
  }
}

///|
/// [occur_meta_evd ~metas sigma mv c]
fn unif_occur_meta_evd(
  metas : Meta,
  sigma : @engine.EvarMap,
  mv : Int32,
  c : @kernel.Constr,
) -> Bool {
  fn occrec(c : @kernel.Constr) -> Unit raise UnifOccur {
    // Note: evars are not instantiated by terms with metas
    let c = unif_whd_meta(metas, sigma, c)
    match @engine.kind(sigma, c) {
      Meta(mv1) if mv == mv1 => raise UnifOccur
      Evar(_, args) => args.skip_iter(occrec)
      // (not in upstream: deep applications by a loop)
      App(_) =>
        @kernel.fold_app_spine(
          c => @engine.kind(sigma, c),
          (_, c) => occrec(c),
          (),
          c,
        )
      _ => @engine.iter_e(sigma, occrec, c)
    }
  }

  try {
    occrec(c)
    false
  } catch {
    UnifOccur => true
  }
}

///|
/// [abstract_scheme env evd c l lname_typ]: if [lname_typ] is
/// [xn,An;..;x1,A1] and [l] a list of terms, gives [[x1:A1]..[xn:An]c'] such
/// that [c] converts to [([x1:A1]..[xn:An]c' l)].
fn unif_abstract_scheme(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
  l : @list.List[(OrLikeFirst[Occurrences], @kernel.Constr)],
  lname_typ : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
) -> (@kernel.Constr, @engine.EvarMap) raise {
  let mk_lambda_name = (
    n : @kernel.BinderAnnot,
    a : @kernel.Constr,
    b : @kernel.Constr,
  ) => {
    @engine.mk_lambda(
      { ..n, name: @engine.named_hd(env, evd, a, n.name), },
      a,
      b,
    )
  }
  let l = l.rev().to_array()
  let lt = lname_typ.to_array()
  guard l.length() == lt.length() else {
    abort("Invalid_argument: List.fold_left2 (Unification.abstract_scheme)")
  }
  let mut acc = (c, evd)
  for i in 0..<l.length() {
    let (t, evd) = acc
    let (locc, a) = l[i]
    let (na, ta) = lt[i]
    let na = match @engine.kind(evd, a) {
      Var(id) => { ..na, name: Name(id), }
      _ => na
    }
    // [occur_meta ta] test removed for support of eelim/ecase
    acc = if @engine.occur_meta(evd, a) {
      (mk_lambda_name(na, ta, t), evd)
    } else {
      let (t1, evd1) = subst_closed_term_occ(env, evd, locc, a, t)
      (mk_lambda_name(na, ta, t1), evd1)
    }
  }
  acc
}

///|
/// [abstract_list_all env evd typ c l]: abstracts the terms in [l] over [c]
/// to get a term of type [typ]. Precondition: the resulting abstraction is
/// expected to be of type [typ].
pub fn abstract_list_all(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  typ : @kernel.Constr,
  c : @kernel.Constr,
  l : @list.List[@kernel.Constr],
) -> (@engine.EvarMap, (@kernel.Constr, @kernel.Constr)) raise {
  let (ctxt, _) = whd_decompose_prod_n(env, evd, l.length(), typ)
  let l_with_all_occs = l.map(a => (OrLikeFirst::LikeFirst, a))
  let (p, evd) = unif_abstract_scheme(env, evd, c, l_with_all_occs, ctxt)
  let (evd, typp) = try {
    let c = @engine.it_mk_lambda(@engine.Vars::lift(ctxt.length(), c), ctxt)
    recheck_against(env, evd, c, p)
  } catch {
    err =>
      match @lib.Loc::strip(err) {
        @lib.UserError(_) =>
          error_cannot_find_well_typed_abstraction(env, evd, p, l, None)
        @kernel.TypeError(_) =>
          // FIXME: plug back the typing information
          error_cannot_find_well_typed_abstraction(env, evd, p, l, None)
        PretypeError(env1, evd, e) =>
          error_cannot_find_well_typed_abstraction(
            env,
            evd,
            p,
            l,
            Some((env1, e)),
          )
        _ => raise err
      }
  }
  (evd, (p, typp))
}

///|
fn unif_set_occurrences_of_last_arg(
  n : Int32,
) -> @list.List[OccurrenceSelection] {
  guard n > 0 else {
    abort("Failure: tl (Unification.set_occurrences_of_last_arg)")
  }
  let l : Array[OccurrenceSelection] = [AtOccurrences(AllOccurrences)]
  for _ in 1..<n {
    l.push(Unspecified(Abstract))
  }
  @list.List(l)
}

///|
fn unif_occurrence_test(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> (Bool, @engine.EvarMap) raise {
  match @engine.eq_constr_universes(env, sigma, c1, c2) {
    None => (false, sigma)
    Some(cstr) =>
      (true, sigma.add_constraints(cstr)) catch {
        @engine.UniversesDiffer => (false, sigma)
        @kernel.UniverseInconsistency(_) => (false, sigma)
        e => raise e
      }
  }
}

///|
fn unif_abstract_list_all_with_dependencies(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  typ : @kernel.Constr,
  c : @kernel.Constr,
  l : @list.List[@kernel.Constr],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let typeclass_candidate = is_maybe_class_type(env, evd, typ)
  let (evd, ev) = @engine.new_evar(typeclass_candidate~, env, evd, typ)
  let ev0 = @engine.dest_evar(evd, ev) catch {
    _ => abort("Unification.abstract_list_all_with_dependencies: destEvar")
  }
  let (evd, ev1) = evar_absorb_arguments(env, evd, ev0, l)
  let n = l.length()
  guard n <= ev1.1.length() else {
    abort("assertion failed (Unification.abstract_list_all_with_dependencies)")
  }
  let argoccs = unif_set_occurrences_of_last_arg(n)
  let (evd, b) = if @engine.occur_meta(evd, c) {
    (evd, false)
  } else {
    second_order_matching(
      default_flags_of(@kernel.transparent_state_empty),
      env,
      evd,
      ev1,
      ((e, s, a, b) => unif_occurrence_test(e, s, a, b), argoccs),
      c,
    )
  }
  if b {
    let p = @engine.nf_evar(evd, ev)
    (evd, p)
  } else {
    error_cannot_find_well_typed_abstraction(env, evd, c, l, None)
  }
}

///|
fn unif_opp_status(s : InstanceConstraint) -> InstanceConstraint {
  match s {
    IsSuperType => IsSubType
    IsSubType => IsSuperType
    Conv => Conv
  }
}

///|
fn unif_add_type_status(
  xy : (InstanceConstraint, InstanceConstraint),
) -> (InstanceStatus, InstanceStatus) {
  ((xy.0, TypeNotProcessed), (xy.1, TypeNotProcessed))
}

///|
fn unif_extract_instance_status(
  pb : @kernel.ConvPb,
) -> (InstanceStatus, InstanceStatus) {
  match pb {
    CUMUL => unif_add_type_status((IsSubType, IsSuperType))
    CONV => unif_add_type_status((Conv, Conv))
  }
}

///|
fn unif_subst_meta_instances(
  sigma : @engine.EvarMap,
  bl : @list.List[Metabinding],
  c : @kernel.Constr,
) -> @kernel.Constr {
  match @engine.kind(sigma, c) {
    Meta(i) =>
      match bl.find(b => b.0 == i) {
        Some(b) => b.1
        None => c
      }
    // (not in upstream: deep applications by a loop)
    App(_) as tv =>
      @kernel.map_app_spine_view(tv, c => @engine.kind(sigma, c), _ => true, x => {
        unif_subst_meta_instances(sigma, bl, x)
      })
    _ => @engine.map_e(sigma, x => unif_subst_meta_instances(sigma, bl, x), c)
  }
}

///|
/// [pose_all_metas_as_evars ~metas env evd t]: [env] should be the context in
/// which the metas live. Returns the new evar map, the new metas and the
/// term.
pub fn pose_all_metas_as_evars(
  metas~ : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@engine.EvarMap, Meta, @kernel.Constr) raise {
  let evdref : Ref[@engine.EvarMap] = { val: evd, }
  let metasref : Ref[Meta] = { val: metas, }
  fn aux(t : @kernel.Constr) -> @kernel.Constr raise {
    match @engine.kind(evdref.val, t) {
      Meta(mv) =>
        match metasref.val.meta_opt_fvalue(mv) {
          Some({ rebus: c, freemetas: mvs, }) => {
            let c = if mvs.is_empty() { c } else { aux(c) }
            metasref.val = Meta::meta_reassign(
              mv,
              (c, (Conv, TypeNotProcessed)),
              metasref.val,
            )
            c
          }
          None => {
            let { rebus: ty, freemetas: mvs, } = match
              metasref.val.meta_ftype(mv) {
              Some(x) => x
              None => raise @library.NotFound
            }
            let ty = if mvs.is_empty() { ty } else { aux(ty) }
            let ty = nf_betaiota(env, evdref.val, ty)
            let src = Meta::evar_source_of_meta(mv, metasref.val)
            let typeclass_candidate = is_maybe_class_type(env, evdref.val, ty)
            let (evd, ev) = @engine.new_evar(
              typeclass_candidate~,
              src~,
              env,
              evdref.val,
              ty,
            )
            let (evd, nmetas) = Meta::meta_assign(
              mv,
              (ev, TypeNotProcessed),
              metasref.val,
              evd,
            )
            evdref.val = evd
            metasref.val = nmetas
            ev
          }
        }
      // (not in upstream: deep applications by a loop)
      App(_) as tv =>
        @kernel.map_app_spine_view(
          tv,
          c => @engine.kind(evdref.val, c),
          _ => true,
          aux,
        )
      _ => @engine.map_e(evdref.val, aux, t)
    }
  }

  let c = aux(t)
  (evdref.val, metasref.val, c)
}

///|
fn unif_solve_pattern_eqn_array(
  envnb : (@kernel.Env, Int32),
  f : @kernel.Constr,
  l : @list.List[Alias],
  c : @kernel.Constr,
  subst : Subst0,
) -> Subst0 raise {
  let (env, nb) = envnb
  let sigma = subst.subst_sigma
  let metas = subst.subst_metam
  match @engine.kind(sigma, f) {
    Meta(k) => {
      // We enforce that the Meta does not depend on the [nb] extra
      // assumptions added by unification to the context
      let env1 = env.pop_rel_context(nb)
      let (sigma, metas, c) = pose_all_metas_as_evars(metas~, env1, sigma, c)
      let c = solve_pattern_eqn(env, sigma, l, c)
      let pb = (Conv, TypeNotProcessed)
      if @engine.Vars::noccur_between(sigma, 1, nb, c) {
        let subst = unif_push_metas(
          sigma,
          (k, @engine.Vars::lift(-nb, c), pb),
          subst,
        )
        { ..subst, subst_metam: metas, }
      } else {
        let l = l.map(of_alias)
        error_cannot_unify_local(env, sigma, (@engine.applist(f, l), c, c))
      }
    }
    Evar(evk, args) => {
      let env1 = env.pop_rel_context(nb)
      let (sigma, metas, c) = pose_all_metas_as_evars(metas~, env1, sigma, c)
      let subst = unif_push_evars(
        sigma,
        ((env, nb), (evk, args), solve_pattern_eqn(env, sigma, l, c)),
        subst,
      )
      { ..subst, subst_metam: metas, }
    }
    _ => abort("assertion failed (Unification.solve_pattern_eqn_array)")
  }
}

///|
fn unif_push(
  d : (@kernel.BinderAnnot, @kernel.Constr),
  envn : (@kernel.Env, Int32),
) -> (@kernel.Env, Int32) {
  (@engine.push_rel_assum(d, envn.0), envn.1 + 1)
}

///|
/// [core_unify_flags]
pub(all) struct CoreUnifyFlags {
  /// What this flag controls was activated with all constants transparent,
  /// even for auto, since Coq V5.10
  modulo_conv_on_closed_terms : @kernel.TransparentState?
  /// This refinement of the conversion on closed terms is activable (and
  /// activated for apply, rewrite but not auto since Feb 2008 for 8.2)
  use_metas_eagerly_in_conv_on_closed_terms : Bool
  use_evars_eagerly_in_conv_on_closed_terms : Bool
  /// This controls which constants are unfoldable; this is on for apply (but
  /// not simple apply) since Feb 2008 for 8.2
  modulo_delta : @kernel.TransparentState
  modulo_delta_types : @kernel.TransparentState
  /// This controls whether meta's applied to arguments have their type
  /// unified with the type of their instance
  check_applied_meta_types : Bool
  /// This solves pattern "?n x1 ... xn = t" when the xi are distinct rels
  use_pattern_unification : Bool
  /// This is implied by use_pattern_unification
  use_meta_bound_pattern_unification : Bool
  /// Evars that are allowed to be instantiated
  allowed_evars : AllowedEvars
  /// No conversion at the root of the term; potentially useful for rewrite
  restrict_conv_on_strict_subterms : Bool
  /// Support betaiota in the reduction (zeta is always used)
  modulo_betaiota : Bool
  /// Support eta in the reduction
  modulo_eta : Bool
}

///|
/// [unify_flags]
pub(all) struct UnificationFlags {
  /// Governs unification of problems of the form "t(?x) = u(?x)" in apply
  core_unify_flags : CoreUnifyFlags
  /// The flags to be used when trying to unify several instances of the
  /// same metavariable
  merge_unify_flags : CoreUnifyFlags
  /// Governs unification of problems of the form "?X a1..an = u" in apply,
  /// hence in rewrite and elim
  subterm_unify_flags : CoreUnifyFlags
  /// Tells in second-order abstraction over subterms which have not been
  /// found in term are allowed
  allow_K_in_toplevel_higher_order_unification : Bool
  /// This says if type classes instances resolution must be used to infer
  /// the remaining evars
  resolve_evars : Bool
}

///|
/// [default_core_unify_flags ()]: default flags for unifying a type against
/// a type (e.g. apply).
pub fn default_core_unify_flags() -> CoreUnifyFlags {
  let ts = @kernel.transparent_state_full
  {
    modulo_conv_on_closed_terms: Some(ts),
    use_metas_eagerly_in_conv_on_closed_terms: true,
    use_evars_eagerly_in_conv_on_closed_terms: false,
    modulo_delta: ts,
    modulo_delta_types: ts,
    check_applied_meta_types: true,
    use_pattern_unification: true,
    use_meta_bound_pattern_unification: true,
    allowed_evars: AllowedEvars::all(),
    restrict_conv_on_strict_subterms: false,
    modulo_betaiota: true,
    modulo_eta: true,
  }
}

///|
let unif_ts_var_full : @kernel.TransparentState = {
  tr_var: @kernel.Pred::full(),
  tr_cst: @kernel.Pred::empty(),
  tr_prj: @kernel.Pred::empty(),
}

///|
/// [default_unify_flags ()]: default flags for first-order or second-order
/// unification of a type against another type (e.g. apply).
pub fn default_unify_flags() -> UnificationFlags {
  let flags = default_core_unify_flags()
  {
    core_unify_flags: flags,
    merge_unify_flags: flags,
    subterm_unify_flags: { ..flags, modulo_delta: unif_ts_var_full, },
    allow_K_in_toplevel_higher_order_unification: false, // Why not?
    resolve_evars: false,
  }
}

///|
fn unif_set_no_delta_core_flags(flags : CoreUnifyFlags) -> CoreUnifyFlags {
  {
    ..flags,
    modulo_conv_on_closed_terms: None,
    modulo_delta: @kernel.transparent_state_empty,
    check_applied_meta_types: false,
    use_pattern_unification: false,
    use_meta_bound_pattern_unification: true,
    modulo_betaiota: false,
  }
}

///|
fn unif_set_no_delta_flags(flags : UnificationFlags) -> UnificationFlags {
  {
    core_unify_flags: unif_set_no_delta_core_flags(flags.core_unify_flags),
    merge_unify_flags: unif_set_no_delta_core_flags(flags.merge_unify_flags),
    subterm_unify_flags: unif_set_no_delta_core_flags(flags.subterm_unify_flags),
    allow_K_in_toplevel_higher_order_unification: flags.allow_K_in_toplevel_higher_order_unification,
    resolve_evars: flags.resolve_evars,
  }
}

///|
/// For the first phase of keyed unification, restrict to conversion
/// (including beta-iota) only on closed terms.
fn unif_set_no_delta_open_core_flags(flags : CoreUnifyFlags) -> CoreUnifyFlags {
  {
    ..flags,
    modulo_delta: @kernel.transparent_state_empty,
    modulo_betaiota: false,
  }
}

///|
fn unif_set_no_delta_open_flags(flags : UnificationFlags) -> UnificationFlags {
  {
    core_unify_flags: unif_set_no_delta_open_core_flags(flags.core_unify_flags),
    merge_unify_flags: unif_set_no_delta_open_core_flags(
      flags.merge_unify_flags,
    ),
    subterm_unify_flags: unif_set_no_delta_open_core_flags(
      flags.subterm_unify_flags,
    ),
    allow_K_in_toplevel_higher_order_unification: flags.allow_K_in_toplevel_higher_order_unification,
    resolve_evars: flags.resolve_evars,
  }
}

///|
/// [default_no_delta_core_unify_flags ()]: default flags for the "simple
/// apply" version of unification of a type against a type.
pub fn default_no_delta_core_unify_flags() -> CoreUnifyFlags {
  {
    ..default_core_unify_flags(),
    modulo_delta: @kernel.transparent_state_empty,
    check_applied_meta_types: false,
    use_pattern_unification: false,
    use_meta_bound_pattern_unification: true,
    modulo_betaiota: false,
  }
}

///|
/// [default_no_delta_unify_flags ts]
pub fn default_no_delta_unify_flags(
  ts : @kernel.TransparentState,
) -> UnificationFlags {
  let flags = default_no_delta_core_unify_flags()
  let flags = {
    ..flags,
    modulo_conv_on_closed_terms: Some(ts),
    modulo_delta_types: ts,
  }
  {
    core_unify_flags: flags,
    merge_unify_flags: flags,
    subterm_unify_flags: flags,
    allow_K_in_toplevel_higher_order_unification: false,
    resolve_evars: false,
  }
}

///|
fn unif_allow_new_evars(sigma : @engine.EvarMap) -> AllowedEvars {
  let undefined = sigma.undefined_map()
  AllowedEvars::from_pred(evk => !undefined.contains(evk))
}

///|
/// [elim_core_flags]: default flags for looking for subterms in elimination
/// tactics.
fn unif_elim_core_flags() -> CoreUnifyFlags {
  { ..default_core_unify_flags(), modulo_betaiota: false, }
}

///|
/// [elim_flags ()]
pub fn elim_flags() -> UnificationFlags {
  let flags = unif_elim_core_flags()
  {
    core_unify_flags: flags,
    merge_unify_flags: flags,
    subterm_unify_flags: {
      ..flags,
      modulo_delta: @kernel.transparent_state_empty,
    },
    allow_K_in_toplevel_higher_order_unification: true,
    resolve_evars: false,
  }
}

///|
fn unif_elim_no_delta_core_flags() -> CoreUnifyFlags {
  {
    ..unif_elim_core_flags(),
    modulo_delta: @kernel.transparent_state_empty,
    check_applied_meta_types: false,
    use_pattern_unification: false,
    modulo_betaiota: false,
  }
}

///|
/// [elim_no_delta_flags ()]
pub fn elim_no_delta_flags() -> UnificationFlags {
  let flags = unif_elim_no_delta_core_flags()
  {
    core_unify_flags: flags,
    merge_unify_flags: flags,
    subterm_unify_flags: flags,
    allow_K_in_toplevel_higher_order_unification: true,
    resolve_evars: false,
  }
}

///|
/// [set_flags_for_type flags]: on types, we don't restrict unification, but
/// possibly for delta.
fn unif_set_flags_for_type(flags : CoreUnifyFlags) -> CoreUnifyFlags {
  {
    ..flags,
    modulo_delta: flags.modulo_delta_types,
    modulo_conv_on_closed_terms: Some(flags.modulo_delta_types),
    use_pattern_unification: true,
    modulo_betaiota: true,
    modulo_eta: true,
  }
}

///|
fn unif_use_evars_pattern_unification(flags : CoreUnifyFlags) -> Bool {
  flags.use_pattern_unification
}

///|
fn unif_use_metas_pattern_unification(
  sigma : @engine.EvarMap,
  flags : CoreUnifyFlags,
  nb : Int32,
  l : Array[@kernel.Constr],
) -> Bool {
  flags.use_pattern_unification ||
  (
    flags.use_meta_bound_pattern_unification &&
    l
    .iter()
    .all(c => {
      match @engine.kind(sigma, c) {
        Rel(n) => n <= nb
        _ => false
      }
    })
  )
}

///|
/// [unfold_projection_under_eta env ts n c]: checks if [c] is the eta
/// expanded, folded primitive projection of name [n] and unfolds the
/// primitive projection. It respects projection transparency of [ts].
fn unif_unfold_projection_under_eta(
  env : @kernel.Env,
  ts : @kernel.TransparentState,
  n : @kernel.Constant,
  c : @kernel.Constr,
) -> @kernel.Constr? {
  let unfold_projection = (
    p : @kernel.Projection,
    r : @kernel.Relevance,
    c : @kernel.Constr,
  ) => {
    if ts.is_transparent_projection(p.repr) {
      Some(@kernel.Constr::Proj(p.unfold(), r, c))
    } else {
      None
    }
  }
  fn go(
    c : @kernel.Constr,
    lams : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  ) -> @kernel.Constr? {
    match c {
      Lambda(b, t, c) => go(c, lams.prepend((b, t)))
      Proj(p, r, c) if n == env.projection_repr_constant(p.repr) =>
        match unfold_projection(p, r, c) {
          None => None
          Some(c) =>
            Some(
              lams.fold(init=c, (c, bt) => @kernel.Constr::Lambda(bt.0, bt.1, c)),
            )
        }
      _ => None
    }
  }

  go(c, @list.List([]))
}

///|
/// [key]
priv enum UnifKey {
  IsKey(@kernel.TableKey)
  IsProj(@kernel.Projection, @kernel.Relevance, @kernel.Constr)
}

///|
/// [expand_table_key ~metas ts env sigma args k]
fn unif_expand_table_key(
  metas : Meta,
  ts : @kernel.TransparentState,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  args : Array[@kernel.Constr],
  k : @kernel.TableKey,
) -> (@kernel.Constr, Array[@kernel.Constr])? raise {
  match k {
    ConstKey(c, u) =>
      if PrimitiveProjections::is_transparent_constant(ts, c) {
        let r : Result[@kernel.Constr, @kernel.ConstEvaluationResult] = try
          @engine.constant_value_in(env, sigma, (c, u))
        catch {
          @kernel.NotEvaluableConst(r) => Err(r)
          e => raise e
        } noraise {
          def => Ok(def)
        }
        match r {
          // If we are unfolding a compatibility constant we want to return
          // the unfolded primitive projection directly since we would like
          // to pretend that the compatibility constant itself does not
          // count as an unfolding (delta) step.
          Ok(def) => {
            let unf = unif_unfold_projection_under_eta(env, ts, c, def)
            Some((unf.unwrap_or(def), args))
          }
          Err(IsPrimitive(u, op)) => {
            let nargs = op.arity()
            if nargs > args.length() {
              // [Array.chop] raising [Failure]
              None
            } else {
              let appl = args[nargs:].to_owned()
              let args = args[:nargs].to_owned()
              let args_red = op.kind()
              guard args_red.length() <= args.length() else {
                abort("assertion failed (Unification.expand_table_key)")
              }
              let red = (arg : @kernel.Constr, k : @kernel.ArgKind) => {
                match k {
                  Kparam | Karg => arg
                  Kwhnf => {
                    let flags = @kernel.red_all.add_transparent(ts)
                    clos_whd_flags(flags, env, sigma, arg)
                  }
                }
              }
              guard args.length() == args_red.length() else {
                abort(
                  "Invalid_argument: Array.map2 (Unification.expand_table_key)",
                )
              }
              let args = Array::makei(args.length(), i => {
                red(args[i], args_red[i])
              })
              match cred_native_red_prim(env, sigma, op, u, args) {
                Some(v) => Some((v, appl))
                None => None
              }
            }
          }
          Err(HasRules(u, _, r)) => {
            let mh = metas.meta_handler()
            let sk = stack_append_app(args, @list.List([]))
            let res = try
              apply_rules(
                (ctx, st) => {
                  whd_betaiota_deltazeta_for_iota_state(
                    ts,
                    @engine.push_rel_context(ctx, env),
                    sigma,
                    st,
                    metas=mh,
                  )
                },
                env,
                sigma,
                u,
                r,
                sk,
              )
            catch {
              PatternFailure => None
              e => raise e
            } noraise {
              r => Some(r)
            }
            match res {
              None => None
              Some((rhs, stack)) => {
                let args1 = match stack_list_of_app_stack(stack) {
                  Some(l) => l.to_array()
                  None =>
                    abort("assertion failed (Unification.expand_table_key)")
                }
                Some((rhs, args1))
              }
            }
          }
          Err(_) => None
        }
      } else {
        None
      }
    VarKey(id) =>
      match env.named_body(id) {
        Some(c) => Some((c, args))
        None => None
      }
    RelKey(_) => None
  }
}

///|
/// [expand_key ~metas ts env sigma args k]: the expansion of a primitive
/// projection is its reduction, when its record reduces to a constructor. A
/// folded primitive projection whose record may matter for canonical
/// structure inference is only unfolded.
fn unif_expand_key(
  metas : Meta,
  ts : @kernel.TransparentState,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  args : Array[@kernel.Constr],
  k : UnifKey?,
) -> (@kernel.Constr, Array[@kernel.Constr])? raise {
  match k {
    Some(IsKey(k)) => unif_expand_table_key(metas, ts, env, sigma, args, k)
    Some(IsProj(p, r, c)) => {
      let reduce = () => {
        let mh = metas.meta_handler()
        let p = p.unfold()
        let red = stack_zip(
          sigma,
          whd_betaiota_deltazeta_for_iota_state(
            ts,
            env,
            sigma,
            (c, @list.List([SProj(p, r)])),
            metas=mh,
          ),
        )
        if @engine.eq_constr_e(sigma, @engine.mk_proj(p, r, c), red) {
          None
        } else {
          Some((red, args))
        }
      }
      if !p.unfolded && CSTable::has_canonical_instances(env, sigma, p, c) {
        Some((@engine.mk_proj(p.unfold(), r, c), args))
      } else {
        reduce()
      }
    }
    None => None
  }
}

///|
fn unif_is_app_or_proj(sigma : @engine.EvarMap, c : @kernel.Constr) -> Bool {
  match @engine.kind(sigma, c) {
    App(_) | Proj(_) => true
    _ => false
  }
}

///|
/// [unirec_flags]
priv struct UnirecFlags {
  at_top : Bool
  with_types : Bool
  with_cs : Bool
}

///|
fn unif_subterm_restriction(opt : UnirecFlags, flags : CoreUnifyFlags) -> Bool {
  !opt.at_top && flags.restrict_conv_on_strict_subterms
}

///|
fn unif_key_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  b : UnirecFlags,
  flags : CoreUnifyFlags,
  f : @kernel.Constr,
) -> UnifKey? {
  if unif_subterm_restriction(b, flags) {
    return None
  }
  match @engine.kind(sigma, f) {
    Const(cst, u) if is_transparent(env, EvalConstRef(cst)) &&
      (
        PrimitiveProjections::is_transparent_constant(flags.modulo_delta, cst) ||
        PrimitiveProjections::mem(cst)
      ) => Some(IsKey(ConstKey(cst, u)))
    Var(id) if is_transparent(env, EvalVarRef(id)) &&
      flags.modulo_delta.is_transparent_variable(id) => Some(IsKey(VarKey(id)))
    Proj(p, r, c) if p.unfolded ||
      (
        is_transparent(env, EvalProjectionRef(p.repr)) &&
        flags.modulo_delta.is_transparent_projection(p.repr)
      ) => Some(IsProj(p, r, c))
    _ => None
  }
}

///|
fn unif_translate_key(k : UnifKey) -> @kernel.Evaluable? {
  match k {
    IsKey(ConstKey(cst, _)) => Some(EvalConstRef(cst))
    IsKey(VarKey(id)) => Some(EvalVarRef(id))
    IsKey(RelKey(_)) => None
    IsProj(p, _, _) => Some(EvalProjectionRef(p.repr))
  }
}

///|
fn unif_oracle_order(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cf1 : UnifKey?,
  cf2 : UnifKey?,
) -> Bool? {
  match cf1 {
    None =>
      match cf2 {
        None => None
        Some(_) => Some(false)
      }
    Some(k1) =>
      match cf2 {
        None => Some(true)
        Some(k2) => {
          let unfolded = (k : UnifKey) => {
            match k {
              IsProj(p, _, c) =>
                p.unfolded && CSTable::has_canonical_instances(env, sigma, p, c)
              IsKey(_) => false
            }
          }
          // An unfolded primitive projection whose record may matter for
          // canonical structure inference only reduces by unfolding that
          // record: it comes after any other key.
          if unfolded(k1) && !unfolded(k2) {
            Some(false)
          } else if unfolded(k2) && !unfolded(k1) {
            Some(true)
          } else {
            match (k1, k2) {
              (IsProj(p, _, _), IsKey(ConstKey(p1, _))) if env.projection_repr_constant(
                  p.repr,
                ) ==
                p1 => Some(!p.unfolded)
              (IsKey(ConstKey(p, _)), IsProj(p1, _, _)) if p ==
                env.projection_repr_constant(p1.repr) => Some(p1.unfolded)
              _ =>
                Some(
                  env
                  .oracle()
                  .oracle_order(
                    false,
                    unif_translate_key(k1),
                    unif_translate_key(k2),
                  ),
                )
            }
          }
        }
      }
  }
}

///|
fn unif_is_rigid_head(
  sigma : @engine.EvarMap,
  flags : CoreUnifyFlags,
  t : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, t) {
    Const(cst, _) =>
      !PrimitiveProjections::is_transparent_constant(flags.modulo_delta, cst)
    Ind(_) => true
    Construct(_) | Int(_) | Float(_) | String(_) | Array(_) => true
    Fix(_) | CoFix(_) => true
    Rel(_)
    | Var(_)
    | Meta(_)
    | Evar(_)
    | Sort(_)
    | Cast(_)
    | Prod(_)
    | Lambda(_)
    | LetIn(_)
    | App(_)
    | Case(_)
    | Proj(_) => false // Why aren't Prod, Sort rigid heads ?
  }
}

///|
fn unif_constr_cmp(
  pb : @kernel.ConvPb,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags : CoreUnifyFlags,
  nargs~ : Int32 = 0,
  t : @kernel.Constr,
  u : @kernel.Constr,
) -> @engine.EvarMap? raise {
  let cstrs = if pb == CONV {
    @engine.eq_constr_universes(env, sigma, nargs~, t, u)
  } else {
    @engine.leq_constr_universes(env, sigma, nargs~, t, u)
  }
  match cstrs {
    Some(cstrs) =>
      Some(sigma.add_constraints(cstrs)) catch {
        @kernel.UniverseInconsistency(_) => None
        @engine.UniversesDiffer =>
          if unif_is_rigid_head(sigma, flags, t) {
            Some(sigma.add_constraints(cstrs.force())) catch {
              @kernel.UniverseInconsistency(_) => None
              e => raise e
            }
          } else {
            None
          }
        e => raise e
      }
    None => None
  }
}

///|
fn unif_do_reduce(
  metas : Meta,
  ts : @kernel.TransparentState,
  envnb : (@kernel.Env, Int32),
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let mh = metas.meta_handler()
  stack_zip(
    sigma,
    whd_betaiota_deltazeta_for_iota_state(
      ts,
      envnb.0,
      sigma,
      (c, @list.List([])),
      metas=mh,
    ),
  )
}

///|
/// [is_evar_allowed sigma flags evk] of unification.ml.
fn unif_is_evar_allowed(
  sigma : @engine.EvarMap,
  flags : CoreUnifyFlags,
  evk : Int32,
) -> Bool {
  flags.allowed_evars.mem(sigma, evk)
}

///|
fn unif_is_allowed_evar(
  sigma : @engine.EvarMap,
  flags : CoreUnifyFlags,
  c : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, c) {
    Evar(evk, _) => unif_is_evar_allowed(sigma, flags, evk)
    _ => false
  }
}

///|
/// [Not_found] of [subst_defined_metas_evars]
priv suberror UnifSubstNotFound

///|
fn unif_subst_defined_metas_evars(
  sigma : @engine.EvarMap,
  mbe : (
    Meta,
    @list.List[Metabinding],
    @list.List[
      (
        (@kernel.Env, Int32),
        (Int32, @clib.SList[@kernel.Constr]),
        @kernel.Constr,
      ),
    ],
  ),
  c : @kernel.Constr,
) -> @kernel.Constr? {
  let (metas, bl, el) = mbe
  // This seems to be performance-critical, and using the evar-insensitive
  // primitives blow up the time passed in this function.
  if metas.map.is_empty() && bl.is_empty() && el.is_empty() {
    return Some(c)
  }
  fn substrec(c : @kernel.Constr) -> @kernel.Constr raise UnifSubstNotFound {
    match c {
      Meta(i) =>
        match bl.find(b => b.0 == i) {
          Some(b) => substrec(b.1)
          None => raise UnifSubstNotFound
        }
      Evar(evk, args) => {
        let eq = (c1 : @kernel.Constr, c2 : @kernel.Constr) => {
          @kernel.eq_constr(c1, c2)
        }
        let select = (
          e : (
            (@kernel.Env, Int32),
            (Int32, @clib.SList[@kernel.Constr]),
            @kernel.Constr,
          ),
        ) => {
          let (_, (evk1, args1), _) = e
          evk == evk1 && args.equal(args1, eq)
        }
        match el.find(select) {
          Some((_, _, c)) => substrec(c)
          None => {
            let c = @engine.whd_evar(sigma, c)
            @kernel.map_constr(substrec, c)
          }
        }
      }
      // (not in upstream: deep applications by a loop)
      App(_) => @kernel.map_app_spine(c, substrec)
      _ => @kernel.map_constr(substrec, c)
    }
  }

  Some(substrec(c)) catch {
    UnifSubstNotFound => None
  }
}

///|
fn unif_check_compatibility(
  env : @kernel.Env,
  pbty : @kernel.ConvPb,
  flags : CoreUnifyFlags,
  subst : Subst0,
  tyM : @kernel.Constr,
  tyN : @kernel.Constr,
) -> @engine.EvarMap raise {
  let sigma = subst.subst_sigma
  match
    unif_subst_defined_metas_evars(
      sigma,
      (subst.subst_metam, subst.subst_metas, @list.List([])),
      tyM,
    ) {
    None => sigma
    Some(m) =>
      match
        unif_subst_defined_metas_evars(
          sigma,
          (subst.subst_metam, subst.subst_metas, @list.List([])),
          tyN,
        ) {
        None => sigma
        Some(n) =>
          if @engine.is_ground_term(sigma, m) &&
            @engine.is_ground_term(sigma, n) {
            match
              infer_conv(pb=pbty, ts=flags.modulo_delta_types, env, sigma, m, n) {
              Some(sigma) => sigma
              None => error_cannot_unify(env, sigma, (m, n))
            }
          } else {
            sigma
          }
      }
  }
}

///|
fn unif_check_compatibility_nounivs(
  env : @kernel.Env,
  flags : CoreUnifyFlags,
  subst : Subst0,
  tyM : @kernel.Constr,
  tyN : @kernel.Constr,
) -> Unit raise {
  let sigma = subst.subst_sigma
  match
    unif_subst_defined_metas_evars(
      sigma,
      (subst.subst_metam, subst.subst_metas, @list.List([])),
      tyM,
    ) {
    None => ()
    Some(m) =>
      match
        unif_subst_defined_metas_evars(
          sigma,
          (subst.subst_metam, subst.subst_metas, @list.List([])),
          tyN,
        ) {
        None => ()
        Some(n) =>
          if @engine.is_ground_term(sigma, m) &&
            @engine.is_ground_term(sigma, n) {
            if is_conv_nounivs(reds=flags.modulo_delta_types, env, sigma, m, n) {
              ()
            } else {
              error_cannot_unify(env, sigma, (m, n))
            }
          }
      }
  }
}

///|
fn unif_is_neutral(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ts : @kernel.TransparentState,
  t : @kernel.Constr,
) -> Bool {
  let (f, _) = @engine.decompose_app_e(sigma, t)
  match @engine.kind(sigma, f) {
    Const(c, _) =>
      !env.evaluable_constant(c) ||
      !is_transparent(env, EvalConstRef(c)) ||
      !PrimitiveProjections::is_transparent_constant(ts, c)
    Var(id) =>
      !env.evaluable_named(id) ||
      !is_transparent(env, EvalVarRef(id)) ||
      !ts.is_transparent_variable(id)
    Rel(_) => true
    Evar(_) | Meta(_) => true
    Case(_, _, _, _, _, c, _) => unif_is_neutral(env, sigma, ts, c)
    Proj(_, _, c) => unif_is_neutral(env, sigma, ts, c)
    Lambda(_)
    | LetIn(_)
    | Construct(_)
    | CoFix(_)
    | Int(_)
    | Float(_)
    | String(_)
    | Array(_) => false
    Sort(_) | Cast(_) | Prod(_) | Ind(_) => false // Really?
    Fix(_) => false // This is an approximation
    App(_) => abort("assertion failed (Unification.is_neutral)")
  }
}

///|
fn unif_is_eta_constructor_app(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ts : @kernel.TransparentState,
  f : @kernel.Constr,
  l1 : Array[@kernel.Constr],
  term : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, f) {
    Construct(cstr, _) if cstr.idx == 1 => {
      let mib = env.lookup_mind(cstr.ind.mind)
      match mib.mind_packets[cstr.ind.idx].mind_record {
        PrimRecord(projections~, ..) if mib.mind_finite == BiFinite &&
          projections.length() == l1.length() - mib.mind_nparams =>
          // Check that the other term is neutral
          unif_is_neutral(env, sigma, ts, term)
        _ => false
      }
    }
    _ => false
  }
}

///|
fn unif_eta_constructor_app(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : @kernel.Constr,
  l1 : Array[@kernel.Constr],
  term : @kernel.Constr,
) -> (Array[@kernel.Constr], Array[@kernel.Constr]) {
  match @engine.kind(sigma, f) {
    Construct(cstr, u) => {
      let ind = cstr.ind
      let mib = env.lookup_mind(ind.mind)
      match get_projections(env, ind) {
        Some(projs) => {
          let npars = mib.mind_nparams
          guard npars <= l1.length() else {
            abort("Failure: Array.chop (Unification.eta_constructor_app)")
          }
          let pars = l1[:npars].to_owned()
          let l1p = l1[npars:].to_owned()
          let arg = pars + [term]
          let l2 = projs.map(pr => {
            @engine.mk_app_e(
              @engine.mk_const_u(env.projection_repr_constant(pr.0), u),
              arg,
            )
          })
          (l1p, l2)
        }
        None => abort("assertion failed (Unification.eta_constructor_app)")
      }
    }
    _ => abort("assertion failed (Unification.eta_constructor_app)")
  }
}

///|
fn unif_get_type_of_with_metas(
  metas : Meta,
  lax~ : Bool = false,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let metas = (n : Int32) => {
    match metas.meta_ftype(n) {
      Some(b) => Some(b.rebus)
      None => None
    }
  }
  get_type_of(metas~, lax~, env, sigma, c)
}

///|
fn unif_expand_projection_with_metas(
  metas : Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pr : @kernel.Projection,
  c : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  let ty = unif_get_type_of_with_metas(metas, lax=true, env, sigma, c)
  let ((_, u), ind_args) = match find_mrectype(env, sigma, ty) {
    Some(x) => x
    // dummy, caught immediately
    None => error_not_allowed_sprop(env, sigma)
  }
  @engine.mk_app_e(
    @engine.mk_const_u(env.projection_repr_constant(pr.repr), u),
    ind_args.concat(args.prepend(c)).to_array(),
  )
}

///|
/// [careful_infer_conv]: if the terms are irrelevant, check that they have
/// the same type.
fn unif_careful_infer_conv(
  pb~ : @kernel.ConvPb,
  ts~ : @kernel.TransparentState,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  m : @kernel.Constr,
  n : @kernel.Constr,
) -> @engine.EvarMap? raise {
  if is_term_irrelevant(env, sigma, m) && is_term_irrelevant(env, sigma, n) {
    let tm = get_type_of(env, sigma, m)
    let tn = get_type_of(env, sigma, n)
    match infer_conv(pb=CONV, ts~, env, sigma, tm, tn) {
      None => None
      Some(sigma) => infer_conv(pb~, ts~, env, sigma, m, n)
    }
  } else {
    infer_conv(pb~, ts~, env, sigma, m, n)
  }
}

///|
/// [maybe_ground]
priv enum MaybeGround {
  Ground
  NotGround
  Unknown
}

///|
fn[A] unif_error_cannot_unify_local(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mnp : (
    (@kernel.Constr, MaybeGround),
    (@kernel.Constr, MaybeGround),
    @kernel.Constr,
  ),
) -> A raise {
  let (m, n, p) = mnp
  error_cannot_unify_local(env, sigma, (m.0, n.0, p))
}

///|
fn unif_fast_occur_meta_or_undefined_evar(
  sigma : @engine.EvarMap,
  cg : (@kernel.Constr, MaybeGround),
) -> Bool {
  match cg.1 {
    Unknown => unif_occur_meta_or_undefined_evar(sigma, cg.0)
    Ground => false
    NotGround => true
  }
}

///|
/// [orig_term]: the term a side of a problem was before being reduced or
/// unfolded, when it was headed by a primitive projection. It is used at
/// most once.
priv enum OrigTerm {
  NoOrig
  Orig(@kernel.Constr)
  UsedOrig
}

///|
/// [side]: a side of a problem, see [expand].
priv enum Side {
  SideM
  SideN
}

///|
/// [exposed_head]: what an unfolding of one side exposes at its head, while
/// the reduction of a projection is pending on the other side.
priv enum ExposedHead {
  ExposesSame
  ExposesRelevant
  ExposesNothing
}

///|
type UnifOrig = (OrigTerm, OrigTerm, Side?)

///|
let unif_no_orig : UnifOrig = (NoOrig, NoOrig, None)

///|
fn unif_orig_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  o : OrigTerm,
  c : @kernel.Constr,
) -> OrigTerm {
  match o {
    Orig(_) | UsedOrig => o
    NoOrig =>
      match @engine.kind(sigma, @engine.decompose_app_e(sigma, c).0) {
        Proj(p, _, r) if CSTable::has_canonical_instances(env, sigma, p, r) =>
          Orig(c)
        _ => NoOrig
      }
  }
}

///|
fn unif_orig_left(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  orig : UnifOrig,
  c : @kernel.Constr,
) -> UnifOrig {
  let (om, on, _) = orig
  (unif_orig_of(env, sigma, om, c), on, None)
}

///|
fn unif_orig_right(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  orig : UnifOrig,
  c : @kernel.Constr,
) -> UnifOrig {
  let (om, on, _) = orig
  (om, unif_orig_of(env, sigma, on, c), None)
}

///|
/// [is_kept_projection]: a term headed by an unfolded primitive projection
/// whose record may matter for canonical structure inference.
fn unif_is_kept_projection(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, @engine.decompose_app_e(sigma, c).0) {
    Proj(p, _, r) =>
      p.unfolded && CSTable::has_canonical_instances(env, sigma, p, r)
    _ => false
  }
}

///|
/// [is_canonical_projection]: the same for a projection in any form.
fn unif_is_canonical_projection(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, @engine.decompose_app_e(sigma, c).0) {
    Proj(p, _, r) => CSTable::has_canonical_instances(env, sigma, p, r)
    _ => false
  }
}

///|
fn unif_other_side(s : Side) -> Side {
  match s {
    SideM => SideN
    SideN => SideM
  }
}

///|
fn unif_same_side(s : Side, s1 : Side) -> Bool {
  match (s, s1) {
    (SideM, SideM) | (SideN, SideN) => true
    _ => false
  }
}

///|
/// [only_unfolds]: expanding the key of a folded projection which has
/// canonical instances only unfolds it.
fn unif_only_unfolds(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  k : UnifKey?,
) -> Bool {
  match k {
    Some(IsProj(p, _, c)) =>
      !p.unfolded && CSTable::has_canonical_instances(env, sigma, p, c)
    _ => false
  }
}

///|
/// [expanded_orig env sigma ~tried side orig cM cN]
fn unif_expanded_orig(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tried : Side?,
  side : Side,
  orig : UnifOrig,
  cM : @kernel.Constr,
  cN : @kernel.Constr,
) -> UnifOrig {
  let (om, on, _) = match side {
    SideM => unif_orig_left(env, sigma, orig, cM)
    SideN => unif_orig_right(env, sigma, orig, cN)
  }
  let other = match side {
    SideM => cN
    SideN => cM
  }
  let tried = match tried {
    Some(s) if unif_same_side(s, unif_other_side(side)) &&
      unif_is_kept_projection(env, sigma, other) => tried
    _ => None
  }
  (om, on, tried)
}

///|
/// [unfolded_orig env sigma ~tried ~reduced side c' orig cM cN]
fn unif_unfolded_orig(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tried : Side?,
  reduced : (Side, @kernel.Constr, @kernel.Constr)?,
  side : Side,
  c1 : @kernel.Constr,
  orig : UnifOrig,
  cM : @kernel.Constr,
  cN : @kernel.Constr,
) -> (UnifOrig, (Side, @kernel.Constr, @kernel.Constr)?) {
  let (om, on, tried) = unif_expanded_orig(
    env, sigma, tried, side, orig, cM, cN,
  )
  match (reduced, side) {
    (Some((SideM, _, _)), SideM) | (Some((SideN, _, _)), SideN) =>
      ((om, on, Some(side)), reduced)
    (Some((SideN, rM, rN)), SideM) if @engine.eq_constr_e(sigma, rM, cM) =>
      ((om, on, Some(SideN)), Some((SideN, c1, rN)))
    (Some((SideM, rM, rN)), SideN) if @engine.eq_constr_e(sigma, rN, cN) =>
      ((om, on, Some(SideM)), Some((SideM, rM, c1)))
    _ => ((om, on, tried), None)
  }
}
