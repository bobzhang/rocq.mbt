// Port of plugins/extraction/mlutil.ml (+ mlutil.mli), first part: the
// utility functions over ML types (with and without metas), the ML type
// environment [Mlenv], signatures, and the generic functions over ML terms
// (maps, iterations, de Bruijn operations, patterns, lambdas, eta). The
// simplification functions ([normalize], [optimize_fix], [inline], ...)
// are in mlutil_part2.mbt.
//
// Deviations:
// - Names. [Mlutil.type_expand] is [mlutil_type_expand] (Table's option
//   getter keeps [type_expand], see the naming convention in miniml.mbt);
//   [var2var'] is [var2var_prime]; [Mlenv.t] is the struct [Mlenv] with
//   the methods [Mlenv::empty], [get], [push_gen], [push_type],
//   [push_std_type].
// - Exceptions. [Impossible] (exported) is the suberror [Impossible];
//   the private [Found] and [Toplevel] are file-private suberrors
//   ([MluFound], [MluToplevel]). Functions that raise [Impossible] are
//   typed [raise Impossible]; those which catch it are non-raising.
//   [assert false] aborts.
// - Physical equalities. [k1 == k2] on [kill_reason] ([eq_ml_type],
//   [eq_ml_ast]), [b' == b] in [dump_unused_vars] and the
//   [List.Smart.map] / [Array.Smart.map] it uses are [physical_equal];
//   [b == Keep], [List.memq Keep], [i == Dummy] and [lang () == Scheme]
//   (constant constructors) are structural tests.
// - [abbrev_map] ([global -> ml_type option]) may raise (Extraction's
//   [mlt_env] extracts types): [mlutil_type_expand], [type_to_sign],
//   [type_to_signature], [type_expunge_from_sign] and [type_expunge] are
//   error-polymorphic in their [abbrev_map] argument (PORTING.md,
//   "Higher-order functions"); [AbbrevMap] names the raising type.
// - Partial list operations. The [List.nth] of [type_subst_list] and
//   [dump_unused_vars], the [List.combine] of [mgu] and the array access
//   of [general_optimize_fix] cannot fail on a well-formed (closed,
//   well-scoped, well-kinded) ML term or type, and abort instead of
//   raising OCaml's [Failure] / [Invalid_argument]; so do the private
//   [List.skipn]/[chop]/[firstn] helpers, whose length conditions are
//   checked by their callers.
// - Evaluation order. [ast_map] and [ast_map_lift] apply [f] to the
//   arguments of a constructor right to left (OCaml's order for
//   constructor arguments) and [List.map]/[Array.map] left to right.
// - [is_program_branch]'s [Scanf.sscanf s "program_branch_%d%!"] is a
//   private parser of the same language (an optionally signed decimal
//   integer with [_] separators after the first digit, fitting OCaml's
//   63-bit [int], then the end of the string).
// - [Int.Set] / [Cset] are sorted sets; [Int.Map] (in [generalization])
//   is a sorted map.

///|
/// [exception Impossible]
pub suberror Impossible

///|
/// [exception Found] (private)
priv suberror MluFound

// Names operations.

///|
/// [eq_global g1 g2]
fn eq_global(g1 : Global, g2 : Global) -> Bool {
  @kernel.GlobRef::raw_compare(g1.glob, g2.glob) == 0
}

///|
/// [anonymous_name]
pub let anonymous_name : String = "x"

///|
/// [dummy_name]
pub let dummy_name : String = "_"

///|
/// [anonymous]
fn anonymous() -> MlIdent {
  Id(anonymous_name)
}

///|
/// [id_of_name na]
pub fn id_of_name(na : @kernel.Name) -> String {
  match na {
    Anonymous => anonymous_name
    Name(id) if id == dummy_name => anonymous_name
    Name(id) => id
  }
}

///|
/// [id_of_mlid id]
pub fn id_of_mlid(id : MlIdent) -> String {
  match id {
    Dummy => dummy_name
    Id(id) => id
    Tmp(id) => id
  }
}

///|
/// [tmp_id id]
pub fn tmp_id(id : MlIdent) -> MlIdent {
  match id {
    Id(id) => Tmp(id)
    a => a
  }
}

///|
/// [is_tmp id]
fn is_tmp(id : MlIdent) -> Bool {
  id is Tmp(_)
}

// Operations upon ML types (with meta).

///|
/// [meta_count]
let meta_count : Ref[Int32] = Ref(0)

///|
/// [reset_meta_count ()]
pub fn reset_meta_count() -> Unit {
  meta_count.val = 0
}

///|
/// [new_meta _]
pub fn[A] new_meta(_x : A) -> MlType {
  meta_count.val += 1
  Tmeta({ id: meta_count.val, contents: None, })
}

///|
/// [eq_ml_type t1 t2]
pub fn eq_ml_type(t1 : MlType, t2 : MlType) -> Bool {
  match (t1, t2) {
    (Tarr(tl1, tr1), Tarr(tl2, tr2)) =>
      eq_ml_type(tl1, tl2) && eq_ml_type(tr1, tr2)
    (Tglob(gr1, t1), Tglob(gr2, t2)) =>
      eq_global(gr1, gr2) && mlu_list_equal(eq_ml_type, t1, t2)
    (Tvar(i1), Tvar(i2)) => i1 == i2
    (TvarPrime(i1), TvarPrime(i2)) => i1 == i2
    (Tmeta(m1), Tmeta(m2)) => eq_ml_meta(m1, m2)
    (Tdummy(k1), Tdummy(k2)) => physical_equal(k1, k2)
    (Tunknown, Tunknown) => true
    (Taxiom, Taxiom) => true
    (
      Tarr(_)
      | Tglob(_)
      | Tvar(_)
      | TvarPrime(_)
      | Tmeta(_)
      | Tdummy(_)
      | Tunknown
      | Taxiom,
      _,
    ) => false
  }
}

///|
/// [eq_ml_meta m1 m2]
fn eq_ml_meta(m1 : MlMeta, m2 : MlMeta) -> Bool {
  m1.id == m2.id &&
  (match (m1.contents, m2.contents) {
    (None, None) => true
    (Some(t1), Some(t2)) => eq_ml_type(t1, t2)
    _ => false
  })
}

///|
/// [List.equal eq l1 l2]
fn[A] mlu_list_equal(
  eq : (A, A) -> Bool,
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> Bool {
  for l1 = l1, l2 = l2 {
    match (l1, l2) {
      (Empty, Empty) => break true
      (More(x1, tail=l1), More(x2, tail=l2)) =>
        if eq(x1, x2) {
          continue l1, l2
        } else {
          break false
        }
      _ => break false
    }
  }
}

///|
/// [Array.equal eq a1 a2]
fn[A] mlu_array_equal(
  eq : (A, A) -> Bool,
  a1 : Array[A],
  a2 : Array[A],
) -> Bool {
  if a1.length() != a2.length() {
    return false
  }
  for i in 0..<a1.length() {
    if !eq(a1[i], a2[i]) {
      return false
    }
  }
  true
}

///|
/// [List.nth l (j-1)] in [type_subst_list] (see the header).
fn[A] mlu_list_nth(l : @list.List[A], n : Int32) -> A {
  match l.nth(n) {
    Some(x) => x
    None => abort("List.nth: ill-formed ML type or term")
  }
}

///|
/// [type_subst_list l t]: simultaneous substitution of
/// [[Tvar 1; ... ; Tvar n]] by [l] in a ML type.
pub fn type_subst_list(l : @list.List[MlType], t : MlType) -> MlType {
  fn subst(t : MlType) -> MlType {
    match t {
      Tvar(j) => mlu_list_nth(l, j - 1)
      Tmeta({ contents: None, .. }) => t
      Tmeta({ contents: Some(u), .. }) => subst(u)
      Tarr(a, b) => {
        let b = subst(b)
        Tarr(subst(a), b)
      }
      Tglob(r, l) => Tglob(r, l.map(subst))
      a => a
    }
  }

  subst(t)
}

///|
/// [type_subst_vect v t]: simultaneous substitution of
/// [[|Tvar 1; ... ; Tvar n|]] by [v] in a ML type.
pub fn type_subst_vect(v : Array[MlType], t : MlType) -> MlType {
  fn subst(t : MlType) -> MlType {
    match t {
      Tvar(j) =>
        if j - 1 >= 0 && j - 1 < v.length() {
          v[j - 1]
        } else {
          abort("type_subst_vect: index out of bounds")
        }
      Tmeta({ contents: None, .. }) => t
      Tmeta({ contents: Some(u), .. }) => subst(u)
      Tarr(a, b) => {
        let b = subst(b)
        Tarr(subst(a), b)
      }
      Tglob(r, l) => Tglob(r, l.map(subst))
      a => a
    }
  }

  subst(t)
}

///|
/// [instantiation (nb, t)]: from a type schema to a type. All [Tvar]
/// become fresh [Tmeta].
pub fn instantiation(s : MlSchema) -> MlType {
  let (nb, t) = s
  type_subst_vect(Array::makei(nb, i => new_meta(i)), t)
}

///|
/// [type_occurs alpha t]: occur-check of a free meta in a type.
fn type_occurs(alpha : Int32, t : MlType) -> Bool {
  match t {
    Tmeta({ id: beta, contents: None, }) => alpha == beta
    Tmeta({ contents: Some(u), .. }) => type_occurs(alpha, u)
    Tarr(t1, t2) => type_occurs(alpha, t1) || type_occurs(alpha, t2)
    Tglob(_, l) => l.any(t => type_occurs(alpha, t))
    Tdummy(_) | Tvar(_) | TvarPrime(_) | Taxiom | Tunknown => false
  }
}

///|
/// [mgu (t1, t2)]: most general unificator.
fn mgu(p : (MlType, MlType)) -> Unit raise Impossible {
  match p {
    (Tmeta(m), Tmeta(m_)) if m.id == m_.id => ()
    (Tmeta(m), t) | (t, Tmeta(m)) =>
      match m.contents {
        Some(u) => mgu((u, t))
        None if type_occurs(m.id, t) => raise Impossible
        None => m.contents = Some(t)
      }
    (Tarr(a, b), Tarr(a_, b_)) => {
      mgu((a, a_))
      mgu((b, b_))
    }
    (Tglob(r, l), Tglob(r_, l_)) if eq_global(r, r_) => {
      if l.length() != l_.length() {
        abort("List.combine: ill-formed ML types")
      }
      l.zip(l_).each(mgu)
    }
    (Tdummy(_), Tdummy(_)) => ()
    (Tvar(i), Tvar(j)) if i == j => ()
    (TvarPrime(i), TvarPrime(j)) if i == j => ()
    (Tunknown, Tunknown) => ()
    (Taxiom, Taxiom) => ()
    _ => raise Impossible
  }
}

///|
/// [skip_typing ()]
fn skip_typing() -> Bool {
  lang() is Scheme
}

///|
/// [needs_magic p]
pub fn needs_magic(p : (MlType, MlType)) -> Bool {
  if skip_typing() {
    false
  } else {
    mgu(p) catch {
      Impossible => return true
    }
    false
  }
}

///|
/// [put_magic_if b a]
pub fn put_magic_if(b : Bool, a : MlAst) -> MlAst {
  if b {
    MLmagic(a)
  } else {
    a
  }
}

///|
/// [put_magic p a]
pub fn put_magic(p : (MlType, MlType), a : MlAst) -> MlAst {
  if needs_magic(p) {
    MLmagic(a)
  } else {
    a
  }
}

///|
/// [generalizable a]
pub fn generalizable(a : MlAst) -> Bool {
  !(lang() is Ocaml) ||
  (match a {
    MLapp(_) => false
    _ => true // TODO, this is just an approximation for the moment
  })
}

// ML type env.

///|
/// An element of [Mlenv.Metaset] ([Set.Make] ordered by the meta's [id]).
priv struct MluMetaElt(MlMeta)

///|
impl Eq for MluMetaElt with fn equal(m, m_) {
  m.0.id == m_.0.id
}

///|
impl Compare for MluMetaElt with fn compare(m, m_) {
  m.0.id.compare(m_.0.id)
}

///|
/// [Mlenv.t]: [env] is the real environment, whereas [free] (tries to)
/// record the free meta variables occurring in [env].
struct Mlenv {
  env : @list.List[MlSchema]
  mut free : @sorted_set.SortedSet[MluMetaElt]
}

///|
/// [Mlenv.empty]
pub fn Mlenv::empty() -> Mlenv {
  { env: @list.List([]), free: @sorted_set.SortedSet::empty(), }
}

///|
/// [Mlenv.get mle n]: returns a instantiated copy of the n-th most
/// recently added type in the environment.
pub fn Mlenv::get(mle : Mlenv, n : Int32) -> MlType {
  if !(mle.env.length() >= n) {
    abort("Mlenv.get: assert false")
  }
  instantiation(mlu_list_nth(mle.env, n - 1))
}

///|
/// [Mlenv.find_free set t]: finds the free meta in a type.
fn mlenv_find_free(
  set : @sorted_set.SortedSet[MluMetaElt],
  t : MlType,
) -> @sorted_set.SortedSet[MluMetaElt] {
  match t {
    Tmeta(m) if m.contents is None => set.insert(MluMetaElt(m))
    Tmeta({ contents: Some(t), .. }) => mlenv_find_free(set, t)
    Tarr(a, b) => mlenv_find_free(mlenv_find_free(set, a), b)
    Tglob(_, l) => l.fold(init=set, mlenv_find_free)
    _ => set
  }
}

///|
/// [Mlenv.clean_free mle]: the [free] set of an environment can be
/// outdate after some unifications. [clean_free] takes care of that.
fn mlenv_clean_free(mle : Mlenv) -> Unit {
  let mut rem = @sorted_set.SortedSet::empty()
  let mut add = @sorted_set.SortedSet::empty()
  let clean = (m : MluMetaElt) => {
    match m.0.contents {
      None => ()
      Some(u) => {
        rem = rem.insert(m)
        add = mlenv_find_free(add, u)
      }
    }
  }
  mle.free.each(clean)
  mle.free = mle.free.difference(rem).union(add)
}

///|
/// [Mlenv.generalization mle t]: from a type to a type schema. If a
/// [Tmeta] is still uninstantiated and does appears in the [mle], then it
/// becomes a [Tvar].
fn mlenv_generalization(mle : Mlenv, t : MlType) -> MlSchema {
  let c = Ref(0)
  let map : Ref[@sorted_map.SortedMap[Int32, Int32]] = Ref(
    @sorted_map.SortedMap::empty(),
  )
  let add_new = (i : Int32) => {
    c.val += 1
    map.val = map.val.insert(i, c.val)
    c.val
  }
  fn meta2var(t : MlType) -> MlType {
    match t {
      Tmeta({ contents: Some(u), .. }) => meta2var(u)
      Tmeta({ id: i, .. } as m) =>
        match map.val.get(i) {
          Some(v) => Tvar(v)
          None =>
            if mle.free.contains(MluMetaElt(m)) {
              t
            } else {
              Tvar(add_new(i))
            }
        }
      Tarr(t1, t2) => {
        let t2 = meta2var(t2)
        Tarr(meta2var(t1), t2)
      }
      Tglob(r, l) => Tglob(r, l.map(meta2var))
      t => t
    }
  }

  // OCaml evaluates the pair right to left: [meta2var t] first
  let t = meta2var(t)
  (c.val, t)
}

///|
/// [Mlenv.push_gen mle t]: adding a type in an environment, after
/// generalizing free meta.
pub fn Mlenv::push_gen(mle : Mlenv, t : MlType) -> Mlenv {
  mlenv_clean_free(mle)
  { env: mle.env.prepend(mlenv_generalization(mle, t)), free: mle.free, }
}

///|
/// [Mlenv.push_type mle t]: adding a type with no [Tvar], hence no
/// generalization needed.
pub fn Mlenv::push_type(mle : Mlenv, t : MlType) -> Mlenv {
  let free = mlenv_find_free(mle.free, t)
  { env: mle.env.prepend((0, t)), free, }
}

///|
/// [Mlenv.push_std_type mle t]: adding a type with no [Tvar] nor [Tmeta].
pub fn Mlenv::push_std_type(mle : Mlenv, t : MlType) -> Mlenv {
  { env: mle.env.prepend((0, t)), free: mle.free, }
}

// Operations upon ML types (without meta).

///|
/// [type_mem_kn kn t]: does a section path occur in a ML type ?
pub fn type_mem_kn(kn : @kernel.MutInd, t : MlType) -> Bool {
  match t {
    Tmeta({ contents: Some(t), .. }) => type_mem_kn(kn, t)
    Tglob(r, l) => occur_kn_in_ref(kn, r) || l.any(t => type_mem_kn(kn, t))
    Tarr(a, b) => type_mem_kn(kn, a) || type_mem_kn(kn, b)
    _ => false
  }
}

///|
/// [type_maxvar t]: greatest variable occurring in [t].
pub fn type_maxvar(t : MlType) -> Int32 {
  fn parse(n : Int32, t : MlType) -> Int32 {
    match t {
      Tmeta({ contents: Some(t), .. }) => parse(n, t)
      Tvar(i) => if i > n { i } else { n }
      Tarr(a, b) => parse(parse(n, a), b)
      Tglob(_, l) => l.fold(init=n, parse)
      _ => n
    }
  }

  parse(0, t)
}

///|
/// [type_decomp t]: from [a -> b -> c] to [[a;b],c].
pub fn type_decomp(t : MlType) -> (@list.List[MlType], MlType) {
  match t {
    Tmeta({ contents: Some(t), .. }) => type_decomp(t)
    Tarr(a, b) => {
      let (l, h) = type_decomp(b)
      (l.prepend(a), h)
    }
    a => (@list.List([]), a)
  }
}

///|
/// [type_recomp (l, t)]: the converse: from [[a;b],c] to [a -> b -> c].
pub fn type_recomp(lt : (@list.List[MlType], MlType)) -> MlType {
  let (l, t) = lt
  match l {
    Empty => t
    More(a, tail=l) => Tarr(a, type_recomp((l, t)))
  }
}

///|
/// [var2var' t]: translating [Tvar] to [Tvar'] to avoid clash.
pub fn var2var_prime(t : MlType) -> MlType {
  match t {
    Tmeta({ contents: Some(t), .. }) => var2var_prime(t)
    Tvar(i) => TvarPrime(i)
    Tarr(a, b) => {
      let b = var2var_prime(b)
      Tarr(var2var_prime(a), b)
    }
    Tglob(r, l) => Tglob(r, l.map(var2var_prime))
    a => a
  }
}

///|
/// [abbrev_map]: the functions taking one are error-polymorphic in it
/// (see the header).
pub type AbbrevMap = (Global) -> MlType? raise

///|
/// [expand] of [type_expand].
fn mlu_expand(env : (Global) -> MlType? raise?, t : MlType) -> MlType raise? {
  match t {
    Tmeta({ contents: Some(t), .. }) => mlu_expand(env, t)
    Tglob(r, l) =>
      match env(r) {
        Some(mlt) => mlu_expand(env, type_subst_list(l, mlt))
        None => Tglob(r, l.map(t => mlu_expand(env, t)))
      }
    Tarr(a, b) => {
      let b = mlu_expand(env, b)
      Tarr(mlu_expand(env, a), b)
    }
    a => a
  }
}

///|
/// [Mlutil.type_expand env t]: delta-reduction of type constants
/// everywhere in a ML type [t]. [env] is a function of type
/// [ml_type_env].
pub fn mlutil_type_expand(
  env : (Global) -> MlType? raise?,
  t : MlType,
) -> MlType raise? {
  if type_expand() {
    mlu_expand(env, t)
  } else {
    t
  }
}

///|
/// [type_simpl t]
pub fn type_simpl(t : MlType) -> MlType {
  mlutil_type_expand(_ => None, t)
}

///|
/// [type_to_sign env t]: generating a signature from a ML type.
pub fn type_to_sign(
  env : (Global) -> MlType? raise?,
  t : MlType,
) -> Sign raise? {
  match mlutil_type_expand(env, t) {
    Tdummy(d) if !conservative_types() => Kill(d)
    _ => Keep
  }
}

///|
/// [type_to_signature env t]
pub fn type_to_signature(
  env : (Global) -> MlType? raise?,
  t : MlType,
) -> Signature raise? {
  fn f(t : MlType) -> Signature {
    match t {
      Tmeta({ contents: Some(t), .. }) => f(t)
      Tarr(Tdummy(d), b) if !conservative_types() => f(b).prepend(Kill(d))
      Tarr(_, b) => f(b).prepend(Keep)
      _ => @list.List([])
    }
  }

  f(mlutil_type_expand(env, t))
}

///|
/// [isKill s]
pub fn isKill(s : Sign) -> Bool {
  s is Kill(_)
}

///|
/// [isTdummy t]
pub fn isTdummy(t : MlType) -> Bool {
  t is Tdummy(_)
}

///|
/// [isMLdummy a]
pub fn isMLdummy(a : MlAst) -> Bool {
  a is MLdummy(_)
}

///|
/// [sign_of_id id]
fn sign_of_id(id : MlIdent) -> Sign {
  match id {
    Dummy => Kill(Kprop)
    Id(_) | Tmp(_) => Keep
  }
}

///|
/// [sign_kind]: classification of signatures.
#derive(Eq, Debug)
pub(all) enum SignKind {
  EmptySig
  NonLogicalSig // at least a [Keep]
  SafeLogicalSig // only [Kill Ktype]
  UnsafeLogicalSig // No [Keep], not all [Kill Ktype]
}

///|
/// [sign_kind s]
pub fn sign_kind(s : Signature) -> SignKind {
  match s {
    Empty => EmptySig
    More(Keep, ..) => NonLogicalSig
    More(Kill(k), tail=s) =>
      match (k, sign_kind(s)) {
        (_, NonLogicalSig) => NonLogicalSig
        (Ktype, SafeLogicalSig | EmptySig) => SafeLogicalSig
        (_, _) => UnsafeLogicalSig
      }
  }
}

///|
/// [sign_no_final_keeps s]: removing the final [Keep] in a signature.
pub fn sign_no_final_keeps(s : Signature) -> Signature {
  match s {
    Empty => @list.List([])
    More(k, tail=s) =>
      match (k, sign_no_final_keeps(s)) {
        (Keep, Empty) => @list.List([])
        (k, l) => l.prepend(k)
      }
  }
}

///|
/// [expunge] of [type_expunge_from_sign].
fn mlu_expunge(
  env : (Global) -> MlType? raise?,
  s : Signature,
  t : MlType,
) -> MlType raise? {
  match (s, t) {
    (Empty, _) => t
    (More(Keep, tail=s), Tarr(a, b)) => Tarr(a, mlu_expunge(env, s, b))
    (More(Kill(_), tail=s), Tarr(_, b)) => mlu_expunge(env, s, b)
    (_, Tmeta({ contents: Some(t), .. })) => mlu_expunge(env, s, t)
    (_, Tglob(r, l)) =>
      match env(r) {
        Some(mlt) => mlu_expunge(env, s, type_subst_list(l, mlt))
        None => abort("type_expunge_from_sign: assert false")
      }
    _ => abort("type_expunge_from_sign: assert false")
  }
}

///|
/// [type_expunge_from_sign env s t]: removing [Tdummy] from the top level
/// of a ML type.
pub fn type_expunge_from_sign(
  env : (Global) -> MlType? raise?,
  s : Signature,
  t : MlType,
) -> MlType raise? {
  let t = mlu_expunge(env, sign_no_final_keeps(s), t)
  if !(lang() is Haskell) && sign_kind(s) is UnsafeLogicalSig {
    Tarr(Tdummy(Kprop), t)
  } else {
    t
  }
}

///|
/// [type_expunge env t]
pub fn type_expunge(
  env : (Global) -> MlType? raise?,
  t : MlType,
) -> MlType raise? {
  type_expunge_from_sign(env, type_to_signature(env, t), t)
}

// Generic functions over ML ast terms.

///|
/// [mlapp f a]
pub fn mlapp(f : MlAst, a : @list.List[MlAst]) -> MlAst {
  if a.is_empty() {
    f
  } else {
    MLapp(f, a)
  }
}

///|
/// [eq_ml_ident i1 i2]
fn eq_ml_ident(i1 : MlIdent, i2 : MlIdent) -> Bool {
  match (i1, i2) {
    (Dummy, Dummy) => true
    (Id(id1), Id(id2)) => id1 == id2
    (Tmp(id1), Tmp(id2)) => id1 == id2
    (Dummy, Id(_) | Tmp(_))
    | (Id(_), Dummy | Tmp(_))
    | (Tmp(_), Dummy | Id(_)) => false
  }
}

///|
/// [eq_ml_ast t1 t2]
pub fn eq_ml_ast(t1 : MlAst, t2 : MlAst) -> Bool {
  match (t1, t2) {
    (MLrel(i1), MLrel(i2)) => i1 == i2
    (MLapp(f1, t1), MLapp(f2, t2)) =>
      eq_ml_ast(f1, f2) && mlu_list_equal(eq_ml_ast, t1, t2)
    (MLlam(na1, t1), MLlam(na2, t2)) =>
      eq_ml_ident(na1, na2) && eq_ml_ast(t1, t2)
    (MLletin(na1, c1, t1), MLletin(na2, c2, t2)) =>
      eq_ml_ident(na1, na2) && eq_ml_ast(c1, c2) && eq_ml_ast(t1, t2)
    (MLglob(gr1), MLglob(gr2)) => eq_global(gr1, gr2)
    (MLcons(t1, gr1, c1), MLcons(t2, gr2, c2)) =>
      eq_ml_type(t1, t2) &&
      eq_global(gr1, gr2) &&
      mlu_list_equal(eq_ml_ast, c1, c2)
    (MLtuple(t1), MLtuple(t2)) => mlu_list_equal(eq_ml_ast, t1, t2)
    (MLcase(t1, c1, p1), MLcase(t2, c2, p2)) =>
      eq_ml_type(t1, t2) &&
      eq_ml_ast(c1, c2) &&
      mlu_array_equal(eq_ml_branch, p1, p2)
    (MLfix(i1, id1, t1), MLfix(i2, id2, t2)) =>
      i1 == i2 &&
      mlu_array_equal((a, b) => a == b, id1, id2) &&
      mlu_array_equal(eq_ml_ast, t1, t2)
    (MLexn(e1), MLexn(e2)) => e1 == e2
    (MLdummy(k1), MLdummy(k2)) => physical_equal(k1, k2)
    (MLaxiom(_), MLaxiom(_)) => true // ignore the name of the axiom
    (MLmagic(t1), MLmagic(t2)) => eq_ml_ast(t1, t2)
    (MLuint(i1), MLuint(i2)) => i1 == i2
    (MLfloat(f1), MLfloat(f2)) => @kernel.float64_equal(f1, f2)
    (MLstring(s1), MLstring(s2)) => @kernel.pstring_equal(s1, s2)
    (MLparray(t1, def1), MLparray(t2, def2)) =>
      mlu_array_equal(eq_ml_ast, t1, t2) && eq_ml_ast(def1, def2)
    (
      MLrel(_)
      | MLapp(_)
      | MLlam(_)
      | MLletin(_)
      | MLglob(_)
      | MLcons(_)
      | MLtuple(_)
      | MLcase(_)
      | MLfix(_)
      | MLexn(_)
      | MLdummy(_)
      | MLaxiom(_)
      | MLmagic(_)
      | MLuint(_)
      | MLfloat(_)
      | MLstring(_)
      | MLparray(_),
      _,
    ) => false
  }
}

///|
/// [eq_ml_pattern p1 p2]
fn eq_ml_pattern(p1 : MlPattern, p2 : MlPattern) -> Bool {
  match (p1, p2) {
    (Pcons(gr1, p1), Pcons(gr2, p2)) =>
      eq_global(gr1, gr2) && mlu_list_equal(eq_ml_pattern, p1, p2)
    (Ptuple(p1), Ptuple(p2)) => mlu_list_equal(eq_ml_pattern, p1, p2)
    (Prel(i1), Prel(i2)) => i1 == i2
    (Pwild, Pwild) => true
    (Pusual(gr1), Pusual(gr2)) => eq_global(gr1, gr2)
    _ => false
  }
}

///|
/// [eq_ml_branch (id1, p1, t1) (id2, p2, t2)]
fn eq_ml_branch(b1 : MlBranch, b2 : MlBranch) -> Bool {
  let (id1, p1, t1) = b1
  let (id2, p2, t2) = b2
  mlu_list_equal(eq_ml_ident, id1, id2) &&
  eq_ml_pattern(p1, p2) &&
  eq_ml_ast(t1, t2)
}

///|
/// [iter] of [ast_iter_rel].
fn mlu_iter_rel(
  f : (Int32) -> Unit raise?,
  n : Int32,
  t : MlAst,
) -> Unit raise? {
  match t {
    MLrel(i) => f(i - n)
    MLlam(_, a) => mlu_iter_rel(f, n + 1, a)
    MLletin(_, a, b) => {
      mlu_iter_rel(f, n, a)
      mlu_iter_rel(f, n + 1, b)
    }
    MLcase(_, a, v) => {
      mlu_iter_rel(f, n, a)
      v.each(b => mlu_iter_rel(f, n + b.0.length(), b.2))
    }
    MLfix(_, ids, v) => {
      let k = ids.length()
      v.each(a => mlu_iter_rel(f, n + k, a))
    }
    MLapp(a, l) => {
      mlu_iter_rel(f, n, a)
      l.each(a => mlu_iter_rel(f, n, a))
    }
    MLcons(_, _, l) | MLtuple(l) => l.each(a => mlu_iter_rel(f, n, a))
    MLmagic(a) => mlu_iter_rel(f, n, a)
    MLparray(t, def) => {
      t.each(a => mlu_iter_rel(f, n, a))
      mlu_iter_rel(f, n, def)
    }
    MLglob(_)
    | MLexn(_)
    | MLdummy(_)
    | MLaxiom(_)
    | MLuint(_)
    | MLfloat(_)
    | MLstring(_) => ()
  }
}

///|
/// [ast_iter_rel f t]: applies [f] on every [MLrel] in t. It takes care of
/// the number of bingings crossed before reaching the [MLrel].
fn ast_iter_rel(f : (Int32) -> Unit raise?, t : MlAst) -> Unit raise? {
  mlu_iter_rel(f, 0, t)
}

///|
/// [ast_map f t]: map over asts. Warning: in [ast_map] we assume that [f]
/// does not change the type of [MLcons] and of [MLcase] heads.
pub fn ast_map(f : (MlAst) -> MlAst raise?, t : MlAst) -> MlAst raise? {
  match t {
    MLlam(i, a) => MLlam(i, f(a))
    MLletin(i, a, b) => {
      let b = f(b)
      MLletin(i, f(a), b)
    }
    MLcase(typ, a, v) => {
      let v = v.map(br => (br.0, br.1, f(br.2)))
      MLcase(typ, f(a), v)
    }
    MLfix(i, ids, v) => MLfix(i, ids, v.map(f))
    MLapp(a, l) => {
      let l = l.map(f)
      MLapp(f(a), l)
    }
    MLcons(typ, c, l) => MLcons(typ, c, l.map(f))
    MLtuple(l) => MLtuple(l.map(f))
    MLmagic(a) => MLmagic(f(a))
    MLparray(t, def) => {
      let def = f(def)
      MLparray(t.map(f), def)
    }
    MLrel(_)
    | MLglob(_)
    | MLexn(_)
    | MLdummy(_)
    | MLaxiom(_)
    | MLuint(_)
    | MLfloat(_)
    | MLstring(_) as a => a
  }
}

///|
/// [ast_map_lift f n t]: map over asts, with binding depth as parameter.
/// Same warning as for [ast_map]...
pub fn ast_map_lift(
  f : (Int32, MlAst) -> MlAst raise?,
  n : Int32,
  t : MlAst,
) -> MlAst raise? {
  match t {
    MLlam(i, a) => MLlam(i, f(n + 1, a))
    MLletin(i, a, b) => {
      let b = f(n + 1, b)
      MLletin(i, f(n, a), b)
    }
    MLcase(typ, a, v) => {
      let v = v.map(br => (br.0, br.1, f(n + br.0.length(), br.2)))
      MLcase(typ, f(n, a), v)
    }
    MLfix(i, ids, v) => {
      let k = ids.length()
      MLfix(i, ids, v.map(a => f(k + n, a)))
    }
    MLapp(a, l) => {
      let l = l.map(a => f(n, a))
      MLapp(f(n, a), l)
    }
    MLcons(typ, c, l) => MLcons(typ, c, l.map(a => f(n, a)))
    MLtuple(l) => MLtuple(l.map(a => f(n, a)))
    MLmagic(a) => MLmagic(f(n, a))
    MLparray(t, def) => {
      let def = f(n, def)
      MLparray(t.map(a => f(n, a)), def)
    }
    MLrel(_)
    | MLglob(_)
    | MLexn(_)
    | MLdummy(_)
    | MLaxiom(_)
    | MLuint(_)
    | MLfloat(_)
    | MLstring(_) as a => a
  }
}

///|
/// [ast_iter f t]: iter over asts.
pub fn ast_iter(f : (MlAst) -> Unit raise?, t : MlAst) -> Unit raise? {
  match t {
    MLlam(_, a) => f(a)
    MLletin(_, a, b) => {
      f(a)
      f(b)
    }
    MLcase(_, a, v) => {
      f(a)
      v.each(br => f(br.2))
    }
    MLfix(_, _, v) => v.each(f)
    MLapp(a, l) => {
      f(a)
      l.each(f)
    }
    MLcons(_, _, l) | MLtuple(l) => l.each(f)
    MLmagic(a) => f(a)
    MLparray(t, def) => {
      t.each(f)
      f(def)
    }
    MLrel(_)
    | MLglob(_)
    | MLexn(_)
    | MLdummy(_)
    | MLaxiom(_)
    | MLuint(_)
    | MLfloat(_)
    | MLstring(_) => ()
  }
}

// Operations concerning De Bruijn indices.

///|
/// [ast_occurs k t]: returns [true] if [(Rel k)] occurs in [t].
pub fn ast_occurs(k : Int32, t : MlAst) -> Bool {
  ast_iter_rel(i => if i == k { raise MluFound }, t) catch {
    MluFound => return true
  }
  false
}

///|
/// [ast_occurs_itvl k k' t]: returns [true] if there is a [(Rel i)] in [t]
/// with [k<=i<=k'].
pub fn ast_occurs_itvl(k : Int32, k_ : Int32, t : MlAst) -> Bool {
  ast_iter_rel(i => if k <= i && i <= k_ { raise MluFound }, t) catch {
    MluFound => return true
  }
  false
}

///|
/// [nb] of [nb_occur_match].
fn mlu_nb(k : Int32, t : MlAst) -> Int32 {
  match t {
    MLrel(i) => if i == k { 1 } else { 0 }
    MLcase(_, a, v) =>
      mlu_nb(k, a) +
      v.fold(init=0, (r, br) => {
        let x = mlu_nb(k + br.0.length(), br.2)
        if r > x {
          r
        } else {
          x
        }
      })
    MLletin(_, a, b) => mlu_nb(k, a) + mlu_nb(k + 1, b)
    MLfix(_, ids, v) => {
      let k = k + ids.length()
      v.fold(init=0, (r, a) => r + mlu_nb(k, a))
    }
    MLlam(_, a) => mlu_nb(k + 1, a)
    MLapp(a, l) => l.fold(init=mlu_nb(k, a), (r, a) => r + mlu_nb(k, a))
    MLcons(_, _, l) | MLtuple(l) => l.fold(init=0, (r, a) => r + mlu_nb(k, a))
    MLmagic(a) => mlu_nb(k, a)
    MLparray(t, def) =>
      t.fold(init=0, (r, a) => r + mlu_nb(k, a)) + mlu_nb(k, def)
    MLglob(_)
    | MLexn(_)
    | MLdummy(_)
    | MLaxiom(_)
    | MLuint(_)
    | MLfloat(_)
    | MLstring(_) => 0
  }
}

///|
/// [nb_occur_match t]: number of occurrences of [Rel 1] in [t], with
/// special treatment of match: occurrences in different branches aren't
/// added, but we rather use max.
fn nb_occur_match(t : MlAst) -> Int32 {
  mlu_nb(1, t)
}

///|
/// [List.Smart.map f l]: [l] itself when [f] returns each element.
fn[A] mlu_list_smart_map(f : (A) -> A, l : @list.List[A]) -> @list.List[A] {
  match l {
    Empty => l
    More(h, tail=tl) => {
      let h_ = f(h)
      let tl_ = mlu_list_smart_map(f, tl)
      if physical_equal(h_, h) && physical_equal(tl_, tl) {
        l
      } else {
        tl_.prepend(h_)
      }
    }
  }
}

///|
/// [Array.Smart.map f a]: [a] itself when [f] returns each element.
fn[A] mlu_array_smart_map(f : (A) -> A, a : Array[A]) -> Array[A] {
  let mut res : Array[A]? = None
  for i in 0..<a.length() {
    let v = a[i]
    let v_ = f(v)
    match res {
      Some(r) => r[i] = v_
      None =>
        if !physical_equal(v, v_) {
          let r = a.copy()
          r[i] = v_
          res = Some(r)
        }
    }
  }
  match res {
    Some(r) => r
    None => a
  }
}

///|
/// [ren] of [dump_unused_vars].
fn mlu_ren(env : @list.List[Ref[Bool]], a : MlAst) -> MlAst {
  match a {
    MLrel(i) => {
      mlu_list_nth(env, i - 1).val = true
      a
    }
    MLlam(id, b) => {
      let occ_id = Ref(false)
      let b_ = mlu_ren(env.prepend(occ_id), b)
      if occ_id.val {
        if physical_equal(b_, b) {
          a
        } else {
          MLlam(id, b_)
        }
      } else {
        MLlam(Dummy, b_)
      }
    }
    MLletin(id, b, c) => {
      let occ_id = Ref(false)
      let b_ = mlu_ren(env, b)
      let c_ = mlu_ren(env.prepend(occ_id), c)
      if occ_id.val {
        if physical_equal(b_, b) && physical_equal(c_, c) {
          a
        } else {
          MLletin(id, b_, c_)
        }
      } else {
        // 'let' without occurrence: shouldn't happen after simpl
        MLletin(Dummy, b_, c_)
      }
    }
    MLcase(t, e, br) => {
      let e_ = mlu_ren(env, e)
      let br_ = mlu_array_smart_map(b => mlu_ren_branch(env, b), br)
      if physical_equal(e_, e) && physical_equal(br_, br) {
        a
      } else {
        MLcase(t, e_, br_)
      }
    }
    MLfix(i, ids, v) => {
      let env_ = @list.List(Array::makei(ids.length(), _ => Ref(false))) + env
      let v_ = mlu_array_smart_map(a => mlu_ren(env_, a), v)
      if physical_equal(v_, v) {
        a
      } else {
        MLfix(i, ids, v_)
      }
    }
    MLapp(b, l) => {
      // OCaml evaluates [let b' = ... and l' = ...] left to right
      let b_ = mlu_ren(env, b)
      let l_ = mlu_list_smart_map(a => mlu_ren(env, a), l)
      if physical_equal(b_, b) && physical_equal(l_, l) {
        a
      } else {
        MLapp(b_, l_)
      }
    }
    MLcons(t, r, l) => {
      let l_ = mlu_list_smart_map(a => mlu_ren(env, a), l)
      if physical_equal(l_, l) {
        a
      } else {
        MLcons(t, r, l_)
      }
    }
    MLtuple(l) => {
      let l_ = mlu_list_smart_map(a => mlu_ren(env, a), l)
      if physical_equal(l_, l) {
        a
      } else {
        MLtuple(l_)
      }
    }
    MLmagic(b) => {
      let b_ = mlu_ren(env, b)
      if physical_equal(b_, b) {
        a
      } else {
        MLmagic(b_)
      }
    }
    MLparray(t, def) => {
      let t_ = mlu_array_smart_map(a => mlu_ren(env, a), t)
      let def_ = mlu_ren(env, def)
      if physical_equal(def_, def) && physical_equal(t_, t) {
        a
      } else {
        MLparray(t_, def_)
      }
    }
    MLglob(_)
    | MLexn(_)
    | MLdummy(_)
    | MLaxiom(_)
    | MLuint(_)
    | MLfloat(_)
    | MLstring(_) => a
  }
}

///|
/// [ren_branch] of [dump_unused_vars].
fn mlu_ren_branch(env : @list.List[Ref[Bool]], tr : MlBranch) -> MlBranch {
  let (ids, p, b) = tr
  let occs = ids.map(_ => Ref(false))
  let b_ = mlu_ren(occs.rev_concat(env), b)
  let ids_ = ids.zip(occs).map(x => if x.1.val { x.0 } else { Dummy })
  if physical_equal(b_, b) && mlu_list_equal(eq_ml_ident, ids, ids_) {
    tr
  } else {
    (ids_, p, b_)
  }
}

///|
/// [dump_unused_vars a]: replace unused variables by _
pub fn dump_unused_vars(a : MlAst) -> MlAst {
  mlu_ren(@list.List([]), a)
}

///|
/// [liftrec] of [ast_lift].
fn mlu_liftrec(k : Int32, n : Int32, a : MlAst) -> MlAst {
  match a {
    MLrel(i) => if i - n < 1 { a } else { MLrel(i + k) }
    a => ast_map_lift((n, a) => mlu_liftrec(k, n, a), n, a)
  }
}

///|
/// [ast_lift k t]: lifts the binding depth of [t] across [k] bindings.
pub fn ast_lift(k : Int32, t : MlAst) -> MlAst {
  if k == 0 {
    t
  } else {
    mlu_liftrec(k, 0, t)
  }
}

///|
/// [ast_pop t]
pub fn ast_pop(t : MlAst) -> MlAst {
  ast_lift(-1, t)
}

///|
/// [permut] of [permut_rels].
fn mlu_permut(k : Int32, k_ : Int32, n : Int32, a : MlAst) -> MlAst {
  match a {
    MLrel(i) => {
      let i_ = i - n
      if i_ < 1 || i_ > k + k_ {
        a
      } else if i_ <= k {
        MLrel(i + k_)
      } else {
        MLrel(i - k)
      }
    }
    a => ast_map_lift((n, a) => mlu_permut(k, k_, n, a), n, a)
  }
}

///|
/// [permut_rels k k' c]: translates [Rel 1 ... Rel k] to [Rel (k'+1) ...
/// Rel (k'+k)] and [Rel (k+1) ... Rel (k+k')] to [Rel 1 ... Rel k'].
fn permut_rels(k : Int32, k_ : Int32, c : MlAst) -> MlAst {
  mlu_permut(k, k_, 0, c)
}

///|
/// [subst] of [ast_subst].
fn mlu_subst(e : MlAst, n : Int32, a : MlAst) -> MlAst {
  match a {
    MLrel(i) => {
      let i_ = i - n
      if i_ == 1 {
        ast_lift(n, e)
      } else if i_ < 1 {
        a
      } else {
        MLrel(i - 1)
      }
    }
    a => ast_map_lift((n, a) => mlu_subst(e, n, a), n, a)
  }
}

///|
/// [ast_subst e t]: substitutes [e] for [Rel 1] in [t]. Lifting (of one
/// binder) is done at the same time.
pub fn ast_subst(e : MlAst, t : MlAst) -> MlAst {
  mlu_subst(e, 0, t)
}

///|
/// [subst] of [gen_subst].
fn mlu_gen_subst(v : Array[MlAst?], d : Int32, n : Int32, a : MlAst) -> MlAst {
  match a {
    MLrel(i) => {
      let i_ = i - n
      if i_ < 1 {
        a
      } else if i_ <= v.length() {
        match v[i_ - 1] {
          None => abort("gen_subst: assert false")
          Some(u) => ast_lift(n, u)
        }
      } else {
        MLrel(i + d)
      }
    }
    a => ast_map_lift((n, a) => mlu_gen_subst(v, d, n, a), n, a)
  }
}

///|
/// [gen_subst v d t]: generalized substitution. Applies to [t] the
/// substitution coded in the [v] array: [(Rel i)] becomes [v.(i-1)]. [d]
/// is the correction applies to [Rel] greater than [Array.length v].
fn gen_subst(v : Array[MlAst?], d : Int32, t : MlAst) -> MlAst {
  mlu_gen_subst(v, d, 0, t)
}

// Operations concerning match patterns

///|
/// [is_basic_pattern p]
pub fn is_basic_pattern(p : MlPattern) -> Bool {
  match p {
    Prel(_) | Pwild => true
    Pusual(_) | Pcons(_) | Ptuple(_) => false
  }
}

///|
/// [has_deep_pattern br]
pub fn has_deep_pattern(br : Array[MlBranch]) -> Bool {
  let deep = (p : MlPattern) => {
    match p {
      Pcons(_, l) | Ptuple(l) => !l.all(is_basic_pattern)
      Pusual(_) | Prel(_) | Pwild => false
    }
  }
  br.iter().any(b => deep(b.1))
}

///|
/// [is_regular_match br]
pub fn is_regular_match(br : Array[MlBranch]) -> Bool {
  if br.is_empty() {
    false // empty match becomes MLexn
  } else {
    let get_r = (b : MlBranch) => {
      let (_, pat, _) = b
      match pat {
        Pusual(r) => r
        Pcons(r, l) => {
          let is_rel = (i : Int32, p : MlPattern) => {
            match p {
              Prel(j) => i == j
              _ => false
            }
          }
          // [List.for_all_i is_rel 1 (List.rev l)]
          let mut ok = true
          l.rev().eachi((k, p) => if !is_rel(k + 1, p) { ok = false })
          if !ok {
            raise Impossible
          }
          r
        }
        _ => raise Impossible
      }
    }
    try {
      let ind = match get_r(br[0]) {
        { glob: ConstructRef(c), .. } => c.ind
        _ => raise Impossible
      }
      let is_ref = (i : Int32, tr : MlBranch) => {
        match get_r(tr) {
          { glob: ConstructRef(c), .. } => c.ind == ind && c.idx == i + 1
          _ => false
        }
      }
      // [Array.for_all_i is_ref 0 br]
      let mut all = true
      for i in 0..<br.length() {
        if !is_ref(i, br[i]) {
          all = false
          break
        }
      }
      all
    } catch {
      Impossible => false
    }
  }
}

// Operations concerning lambdas.

///|
/// [collect_lams MLlam(id1,...MLlam(idn,t)...)]: returns [[idn;...;id1]]
/// and the term [t].
pub fn collect_lams(t : MlAst) -> (@list.List[MlIdent], MlAst) {
  for acc = @list.List([]), t = t {
    match t {
      MLlam(id, t) => continue acc.prepend(id), t
      x => break (acc, x)
    }
  }
}

///|
/// [collect_n_lams n t]: does the same for a precise number of [MLlam].
pub fn collect_n_lams(n : Int32, t : MlAst) -> (@list.List[MlIdent], MlAst) {
  for acc = @list.List([]), n = n, t = t {
    if n == 0 {
      break (acc, t)
    } else {
      match t {
        MLlam(id, t) => continue acc.prepend(id), n - 1, t
        _ => abort("collect_n_lams: assert false")
      }
    }
  }
}

///|
/// [remove_n_lams n t]: just removes some [MLlam].
pub fn remove_n_lams(n : Int32, t : MlAst) -> MlAst {
  if n == 0 {
    t
  } else {
    match t {
      MLlam(_, t) => remove_n_lams(n - 1, t)
      _ => abort("remove_n_lams: assert false")
    }
  }
}

///|
/// [nb_lams t]: gives the number of head [MLlam].
pub fn nb_lams(t : MlAst) -> Int32 {
  match t {
    MLlam(_, t) => 1 + nb_lams(t)
    _ => 0
  }
}

///|
/// [named_lams ids a]: does the converse of [collect_lams].
pub fn named_lams(ids : @list.List[MlIdent], a : MlAst) -> MlAst {
  match ids {
    Empty => a
    More(id, tail=ids) => named_lams(ids, MLlam(id, a))
  }
}

///|
/// [many_lams id a n]: the same for a specific identifier.
fn many_lams(id : MlIdent, a : MlAst, n : Int32) -> MlAst {
  if n == 0 {
    a
  } else {
    many_lams(id, MLlam(id, a), n - 1)
  }
}

///|
/// [anonym_tmp_lams a n]
fn anonym_tmp_lams(a : MlAst, n : Int32) -> MlAst {
  many_lams(Tmp(anonymous_name), a, n)
}

///|
/// [dummy_lams a n]
pub fn dummy_lams(a : MlAst, n : Int32) -> MlAst {
  many_lams(Dummy, a, n)
}

///|
/// [anonym_or_dummy_lams a s]: mixed according to a signature.
pub fn anonym_or_dummy_lams(a : MlAst, s : Signature) -> MlAst {
  match s {
    Empty => a
    More(Keep, tail=s) => MLlam(anonymous(), anonym_or_dummy_lams(a, s))
    More(Kill(_), tail=s) => MLlam(Dummy, anonym_or_dummy_lams(a, s))
  }
}

// Operations concerning eta.

///|
/// [eta_args n]: creates [MLrel n;...;MLrel 1]
fn eta_args(n : Int32) -> @list.List[MlAst] {
  if n == 0 {
    @list.List([])
  } else {
    eta_args(n - 1).prepend(MLrel(n))
  }
}

///|
/// [eta_args_sign n s]: same, but filtered by a signature.
pub fn eta_args_sign(n : Int32, s : Signature) -> @list.List[MlAst] {
  match s {
    Empty => @list.List([])
    More(Keep, tail=s) => eta_args_sign(n - 1, s).prepend(MLrel(n))
    More(Kill(_), tail=s) => eta_args_sign(n - 1, s)
  }
}

///|
/// [test_eta_args_lift k n l]: tests [MLrel (n+k); ... ;MLrel (1+k)]
fn test_eta_args_lift(k : Int32, n : Int32, l : @list.List[MlAst]) -> Bool {
  match l {
    Empty => n == 0
    More(MLrel(m), tail=q) => k + n == m && test_eta_args_lift(k, n - 1, q)
    _ => false
  }
}

///|
/// [List.skipn n l] (the callers check [n <= List.length l]).
fn[A] mlu_list_skipn(n : Int32, l : @list.List[A]) -> @list.List[A] {
  for n = n, l = l {
    if n <= 0 {
      break l
    }
    match l {
      Empty => abort("List.skipn")
      More(_, tail=l) => continue n - 1, l
    }
  }
}

///|
/// [List.firstn n l] (the callers check [n <= List.length l]).
fn[A] mlu_list_firstn(n : Int32, l : @list.List[A]) -> @list.List[A] {
  if n < 0 || n > l.length() {
    abort("firstn")
  }
  l.take(n)
}

///|
/// [List.chop n l] (the callers check [n <= List.length l]).
fn[A] mlu_list_chop(
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) {
  if n < 0 || n > l.length() {
    abort("List.chop")
  }
  (l.take(n), l.drop(n))
}

///|
/// [eta_red e]: computes an eta-reduction.
fn eta_red(e : MlAst) -> MlAst {
  let (ids, t) = collect_lams(e)
  let n = ids.length()
  if n == 0 {
    e
  } else {
    match t {
      MLapp(f, a) => {
        let m = a.length()
        let (ids, body, args) = if m == n {
          (@list.List([]), f, a)
        } else if m < n {
          (mlu_list_skipn(m, ids), f, a)
        } else {
          // m > n
          let (a1, a2) = mlu_list_chop(m - n, a)
          (@list.List([]), MLapp(f, a1), a2)
        }
        let p = args.length()
        if test_eta_args_lift(0, p, args) && !ast_occurs_itvl(1, p, body) {
          named_lams(ids, ast_lift(-p, body))
        } else {
          e
        }
      }
      _ => e
    }
  }
}

///|
/// [atomic_eta_red e]: performs an eta-reduction when the core is atomic
/// and value, or otherwise returns None.
fn atomic_eta_red(e : MlAst) -> MlAst? {
  let (ids, t) = collect_lams(e)
  let n = ids.length()
  match t {
    MLapp(f, a) if test_eta_args_lift(0, n, a) =>
      match f {
        MLrel(k) if k > n => Some(MLrel(k - n))
        MLglob(_) | MLdummy(_) => Some(f)
        _ => None
      }
    _ => None
  }
}

///|
/// [linear_beta_red a t]: computes all head linear beta-reductions
/// possible in [(t a)]. Non-linear head beta-redex become let-in.
fn linear_beta_red(a : @list.List[MlAst], t : MlAst) -> MlAst {
  match (a, t) {
    (Empty, _) => t
    (More(a0, tail=a), MLlam(id, t)) =>
      match nb_occur_match(t) {
        0 => linear_beta_red(a, ast_pop(t))
        1 => linear_beta_red(a, ast_subst(a0, t))
        _ => {
          let a = a.map(x => ast_lift(1, x))
          MLletin(id, a0, linear_beta_red(a, t))
        }
      }
    _ => MLapp(t, a)
  }
}

///|
/// [tmp_head_lams e]
fn tmp_head_lams(e : MlAst) -> MlAst {
  match e {
    MLlam(id, t) => MLlam(tmp_id(id), tmp_head_lams(t))
    e => e
  }
}

///|
/// [is_constant g]
fn is_constant(g : Global) -> Bool {
  g.glob is ConstRef(_)
}

///|
/// [ast_glob_subst s t]: applies a substitution [s] of constants by their
/// body, plus linear beta reductions at modified positions. Moreover, we
/// mark some lambdas as suitable for later linear reduction (this helps
/// the inlining of recursors).
pub fn ast_glob_subst(
  s : @sorted_map.SortedMap[Global, MlAst],
  t : MlAst,
) -> MlAst {
  match t {
    MLapp(MLglob(refe) as f, a) if is_constant(refe) => {
      let a = a.map(e => tmp_head_lams(ast_glob_subst(s, e)))
      match s.get(refe) {
        Some(b) => linear_beta_red(a, b)
        None => MLapp(f, a)
      }
    }
    MLglob(refe) if is_constant(refe) =>
      match s.get(refe) {
        Some(b) => b
        None => t
      }
    _ => ast_map(t => ast_glob_subst(s, t), t)
  }
}
