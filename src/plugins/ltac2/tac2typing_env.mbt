// Port of plugins/ltac2/tac2typing_env.ml: the typing environment of the
// Ltac2 type checker (union-find of type variables, unification,
// generalisation).
//
// Deviations:
// * [UF] is the private [T2tenvUF[A]] (an [Array] of [T2tenvNode]s, its
//   constructors are [UFCanon] / [UFEquiv]); [UF.elt] and [TVar.t] are
//   [Int] ([TVar] is an alias of [Int], so a closed [GlbTypexpr[Int]], e.g.
//   the type returned by an ML object's [ml_intern], is directly a
//   [GlbTypexpr[TVar]]); [TVar.Map] / [UF.Map] are sorted maps keyed by
//   [Int]. The assertions of [UF.union] / [UF.set] abort.
// * [t] is [TypingEnv] (abstract). [Tac2syn.Tac2Scope.t] is
//   [@kernel.KerName].
// * [error = Pp.t Loc.located] is [(@lib.Loc?, @lib.Pp)].
// * Clashing names: [pr_glbtype] is [typing_env_pr_glbtype], [unify] is
//   [typing_env_unify], [subst_type] is [typing_env_subst_type].
// * [Not_found] of [find_var] / [is_used_var] ([Id.Map.find]) is
//   [@library.NotFound]; the [assert false] of [get_errors], [push_ids] and
//   the assertion of [normalize] abort.
// * [Occur] is the private suberror [T2tenvOccur]; [CannotUnify] is a
//   public suberror.
// * [subst_type] keeps OCaml's evaluation order (right-to-left for the two
//   sides of an arrow, left-to-right for the arguments of a [GTypRef]):
//   the substitution of [normalize] / [abstract_var] numbers the variables
//   in that order.

// Union find ----------------------------------------------------------------

///|
priv enum T2tenvNode[A] {
  UFCanon(Int32, A?)
  UFEquiv(Int32)
}

///|
/// [UF.t]
priv struct T2tenvUF[A] {
  mut uf_data : Array[T2tenvNode[A]]
  mut uf_size : Int32
}

///|
fn[A] t2tenv_uf_resize(p : T2tenvUF[A]) -> Unit {
  if p.uf_data.length() == p.uf_size {
    let nsize = 2 * p.uf_size + 1
    let v : Array[T2tenvNode[A]] = Array::make(nsize, UFEquiv(0))
    for i in 0..<p.uf_data.length() {
      v[i] = p.uf_data[i]
    }
    p.uf_data = v
  }
}

///|
/// [UF.create ()]
fn[A] t2tenv_uf_create() -> T2tenvUF[A] {
  { uf_data: [], uf_size: 0, }
}

///|
/// [UF.fresh p]
fn[A] t2tenv_uf_fresh(p : T2tenvUF[A]) -> Int32 {
  t2tenv_uf_resize(p)
  let n = p.uf_size
  p.uf_data[n] = UFCanon(1, None)
  p.uf_size = n + 1
  n
}

///|
/// [UF.lookup n p]
fn[A] t2tenv_uf_lookup(n : Int32, p : T2tenvUF[A]) -> (Int32, Int32, A?) {
  match p.uf_data[n] {
    UFCanon(size, v) => (n, size, v)
    UFEquiv(y) => {
      let res = t2tenv_uf_lookup(y, p)
      let (z, _, _) = res
      if z != y {
        p.uf_data[n] = UFEquiv(z)
      }
      res
    }
  }
}

///|
/// [UF.find n p]
fn[A] t2tenv_uf_find(n : Int32, p : T2tenvUF[A]) -> (Int32, A?) {
  let (x, _, v) = t2tenv_uf_lookup(n, p)
  (x, v)
}

///|
/// [UF.union x y p]
fn[A] t2tenv_uf_union(x : Int32, y : Int32, p : T2tenvUF[A]) -> Unit {
  let xcan = t2tenv_uf_lookup(x, p)
  let (_, size1, _) = xcan
  let ycan = t2tenv_uf_lookup(y, p)
  let (_, size2, _) = ycan
  let (xcan, ycan) = if size1 < size2 { (xcan, ycan) } else { (ycan, xcan) }
  let (x, _, xnode) = xcan
  let (y, _, ynode) = ycan
  guard xnode is None else {
    abort("Tac2typing_env.UF.union: assertion failed")
  }
  guard ynode is None else {
    abort("Tac2typing_env.UF.union: assertion failed")
  }
  p.uf_data[x] = UFEquiv(y)
  p.uf_data[y] = UFCanon(size1 + size2, None)
}

///|
/// [UF.set x v p]
fn[A] t2tenv_uf_set(x : Int32, v : A, p : T2tenvUF[A]) -> Unit {
  let (x, s, v_) = t2tenv_uf_lookup(x, p)
  guard v_ is None else { abort("Tac2typing_env.UF.set: assertion failed") }
  p.uf_data[x] = UFCanon(s, Some(v))
}

// Type variables ------------------------------------------------------------

///|
/// [TVar.t] (= [UF.elt])
pub type TVar = Int32

///|
/// [mix_var]
#derive(Eq, Debug)
pub(all) enum MixVar {
  GVar(Int32)
  LVar(Int32)
}

///|
/// [mix_type_scheme]
pub type MixTypeScheme = (Int32, GlbTypexpr[MixVar])

///|
/// [used]: changing the APIs enough to get which variables are used in
/// random genargs seems very hard so instead we use mutation to detect them.
priv struct T2tenvUsed {
  mut used : Bool
}

///|
/// [t]
struct TypingEnv {
  /// Type schemes of bound variables
  env_var : @sorted_map.SortedMap[String, (MixTypeScheme, T2tenvUsed)]
  /// Currently open scopes
  env_scopes : @list.List[@kernel.KerName]
  /// Unification state
  env_cst : T2tenvUF[GlbTypexpr[Int32]]
  /// Map user-facing type variables to unification variables
  env_als : Ref[@sorted_map.SortedMap[String, Int32]]
  /// Accept unbound type variables
  env_opn : Bool
  /// Recursive type definitions
  env_rec : @sorted_map.SortedMap[String, (@kernel.KerName, Int32)]
  /// True iff in strict mode
  env_strict : Bool
  /// [None] if raise on first error, [Some] if accumulate errors
  env_errs : Ref[@list.List[(@lib.Loc?, @lib.Pp)]]?
  /// Local universe names
  env_univs : @engine.UniverseBinders
}

///|
/// [empty_env ?strict ?accumulate_errors univs ()]
pub fn empty_env(
  strict~ : Bool = true,
  accumulate_errors~ : Bool = false,
  univs : @engine.UniverseBinders,
) -> TypingEnv {
  {
    env_var: @sorted_map.SortedMap::empty(),
    env_scopes: current_scopes(),
    env_cst: t2tenv_uf_create(),
    env_als: Ref(@sorted_map.SortedMap::empty()),
    env_opn: true,
    env_rec: @sorted_map.SortedMap::empty(),
    env_strict: strict,
    env_errs: if accumulate_errors {
      Some(Ref(@list.List([])))
    } else {
      None
    },
    env_univs: univs,
  }
}

///|
/// [add_error ?loc env msg]: in accumulate mode, add the error to the list
/// in the env. Otherwise raise UserError.
pub fn add_error(loc? : @lib.Loc, env : TypingEnv, msg : @lib.Pp) -> Unit raise {
  match env.env_errs {
    None => @lib.user_err(msg, loc?)
    Some(errs) => errs.val = errs.val.prepend((loc, msg))
  }
}

///|
/// [get_errors env]: get accumulated errors. Assertion failure if not in
/// accumulate mode.
pub fn get_errors(env : TypingEnv) -> @list.List[(@lib.Loc?, @lib.Pp)] {
  match env.env_errs {
    None => abort("Tac2typing_env.get_errors: assertion failed")
    Some(errs) => errs.val
  }
}

///|
/// [env_strict env]
pub fn env_strict(env : TypingEnv) -> Bool {
  env.env_strict
}

///|
/// [env_univs env]
pub fn env_univs(env : TypingEnv) -> @engine.UniverseBinders {
  env.env_univs
}

///|
/// [scopes env]
pub fn scopes(env : TypingEnv) -> @list.List[@kernel.KerName] {
  env.env_scopes
}

///|
/// [set_rec self env]
pub fn set_rec(
  self_ : @sorted_map.SortedMap[String, (@kernel.KerName, Int32)],
  env : TypingEnv,
) -> TypingEnv {
  { ..env, env_rec: self_, }
}

///|
/// [reject_unbound_tvar env]
pub fn reject_unbound_tvar(env : TypingEnv) -> TypingEnv {
  { ..env, env_opn: false, }
}

///|
/// [find_rec_var id env]
pub fn find_rec_var(id : String, env : TypingEnv) -> (@kernel.KerName, Int32)? {
  env.env_rec.get(id)
}

///|
/// [mem_var id env]
pub fn mem_var(id : String, env : TypingEnv) -> Bool {
  env.env_var.contains(id)
}

///|
/// [find_var id env]: raises [@library.NotFound].
pub fn find_var(
  id : String,
  env : TypingEnv,
) -> MixTypeScheme raise @library.NotFound {
  match env.env_var.get(id) {
    Some((t, used)) => {
      used.used = true
      t
    }
    None => raise @library.NotFound
  }
}

///|
/// [is_used_var id env]: raises [@library.NotFound].
pub fn is_used_var(
  id : String,
  env : TypingEnv,
) -> Bool raise @library.NotFound {
  match env.env_var.get(id) {
    Some((_, used)) => used.used
    None => raise @library.NotFound
  }
}

///|
/// [bound_vars env]
pub fn bound_vars(env : TypingEnv) -> @sorted_set.SortedSet[String] {
  @sorted_set.SortedSet::from_iter(env.env_var.keys())
}

///|
/// [get_variable0 mem var]
pub fn get_variable0(
  mem : (String) -> Bool,
  var_ : OrRelid[Tacref],
) -> @pretyping.OrVar[Tacref] raise {
  match var_ {
    RelId(qid) => {
      let id = @library.qualid_basename(qid)
      if @library.qualid_is_ident(qid) && mem(id) {
        ArgVar(@lib.CAst::make(id, loc?=qid.loc))
      } else {
        let kn = locate_ltac(qid) catch {
          e if @lib.Loc::strip(e) is @library.NotFound =>
            @lib.user_err(
              @lib.str("Unbound value ") + @library.pr_qualid(qid),
              loc?=qid.loc,
            )
          e => raise e
        }
        ArgArg(kn)
      }
    }
    AbsKn(kn) => ArgArg(kn)
  }
}

///|
/// [get_variable env var]
pub fn get_variable(
  env : TypingEnv,
  var_ : OrRelid[Tacref],
) -> @pretyping.OrVar[Tacref] raise {
  let mem = id => env.env_var.contains(id)
  get_variable0(mem, var_)
}

///|
/// [env_name env]: generate names according to a provided environment.
pub fn env_name(env : TypingEnv) -> (Int32) -> String {
  let mk = (num : Int32) => {
    let base = num % 26
    let rem = num / 26
    let name = Int32::unsafe_to_char(97 + base).to_string()
    let suff = if rem == 0 { "" } else { rem.to_string() }
    name + suff
  }
  let vars = env.env_als.val.fold(init=@sorted_map.SortedMap::empty(), (
    acc,
    id,
    elt,
  ) => acc.insert(elt, id))
  let vars : Ref[@sorted_map.SortedMap[Int32, String]] = Ref(vars)
  fn fresh(n : Int32) -> String {
    let name = mk(n)
    if vars.val.iter().any(p => p.1 == name) {
      fresh(n + 1)
    } else {
      name
    }
  }

  n => {
    match vars.val.get(n) {
      Some(name) => name
      None => {
        let ans = fresh(0)
        vars.val = vars.val.insert(n, ans)
        ans
      }
    }
  }
}

///|
/// [fresh_id env]
pub fn fresh_id(env : TypingEnv) -> Int32 {
  t2tenv_uf_fresh(env.env_cst)
}

///|
/// [get_alias {loc; v = id} env]
pub fn get_alias(lid : @vernac.Lident, env : TypingEnv) -> Int32 raise {
  let id = lid.v
  match env.env_als.val.get(id) {
    Some(n) => n
    None =>
      if env.env_opn {
        let n = fresh_id(env)
        env.env_als.val = env.env_als.val.insert(id, n)
        n
      } else {
        @lib.user_err(
          @lib.str("Unbound type parameter ") + @lib.str(id),
          loc?=lid.loc,
        )
      }
  }
}

///|
/// [push_name id t env]
pub fn push_name(
  id : @kernel.Name,
  t : MixTypeScheme,
  env : TypingEnv,
) -> TypingEnv {
  match id {
    Anonymous => env
    Name(id) =>
      { ..env, env_var: env.env_var.insert(id, (t, { used: false, })), }
  }
}

///|
/// [push_ids ids env]
pub fn push_ids(
  ids : @sorted_map.SortedMap[String, MixTypeScheme],
  env : TypingEnv,
) -> TypingEnv {
  let env_var = ids.fold(init=env.env_var, (acc, id, x) => {
    acc.insert(id, (x, { used: false, }))
  })
  { ..env, env_var, }
}

///|
/// [subst_type subst t]
pub fn[A, B] typing_env_subst_type(
  subst : (A) -> GlbTypexpr[B] raise?,
  t : GlbTypexpr[A],
) -> GlbTypexpr[B] raise? {
  match t {
    GTypVar(id) => subst(id)
    GTypArrow(t1, t2) => {
      let t2 = typing_env_subst_type(subst, t2)
      let t1 = typing_env_subst_type(subst, t1)
      GTypArrow(t1, t2)
    }
    GTypRef(qid, args) =>
      GTypRef(qid, args.map(t => typing_env_subst_type(subst, t)))
  }
}

// First-order unification algorithm -----------------------------------------

///|
/// [is_unfoldable kn]
fn t2tenv_is_unfoldable(kn : @kernel.KerName) -> Bool raise {
  match interp_type(kn).1 {
    GTydDef(Some(_)) => true
    GTydDef(None) | GTydAlg(_) | GTydRec(_) | GTydOpn => false
  }
}

///|
/// [unfold kn args]
fn t2tenv_unfold(
  kn : @kernel.KerName,
  args : @list.List[GlbTypexpr[Int32]],
) -> GlbTypexpr[Int32] raise {
  let (_nparams, def) = interp_type(kn)
  let def = match def {
    GTydDef(Some(t)) => t
    _ => abort("Tac2typing_env.unfold: assertion failed")
  }
  let args = args.to_array()
  let subst = (n : Int32) => args[n]
  typing_env_subst_type(subst, def)
}

///|
/// [kind env t]: view function, allows to ensure head normal forms.
pub fn kind(env : TypingEnv, t : GlbTypexpr[Int32]) -> GlbTypexpr[Int32] raise {
  match t {
    GTypVar(id) => {
      let (id, v) = t2tenv_uf_find(id, env.env_cst)
      match v {
        None => GTypVar(id)
        Some(t) => kind(env, t)
      }
    }
    GTypRef(Other(kn), tl) =>
      if t2tenv_is_unfoldable(kn) {
        kind(env, t2tenv_unfold(kn, tl))
      } else {
        t
      }
    GTypArrow(_) | GTypRef(Tuple(_), _) => t
  }
}

///|
/// [nf env t]: normalize unification variables without unfolding type
/// aliases.
fn t2tenv_nf(env : TypingEnv, t : GlbTypexpr[Int32]) -> GlbTypexpr[Int32] {
  match t {
    GTypVar(id) => {
      let (id, v) = t2tenv_uf_find(id, env.env_cst)
      match v {
        None => GTypVar(id)
        Some(t) => t2tenv_nf(env, t)
      }
    }
    GTypRef(kn, tl) => {
      let tl = tl.map(t => t2tenv_nf(env, t))
      GTypRef(kn, tl)
    }
    GTypArrow(t, u) => {
      let t = t2tenv_nf(env, t)
      let u = t2tenv_nf(env, u)
      GTypArrow(t, u)
    }
  }
}

///|
/// [pr_glbtype env t]
pub fn typing_env_pr_glbtype(
  env : TypingEnv,
  t : GlbTypexpr[Int32],
) -> @lib.Pp raise {
  let t = t2tenv_nf(env, t)
  let name = env_name(env)
  pr_glbtype(name, t)
}

///|
/// [normalize env (count, vars) t]
pub fn normalize(
  env : TypingEnv,
  count_vars : (
    Ref[Int32],
    Ref[@sorted_map.SortedMap[Int32, GlbTypexpr[Int32]]],
  ),
  t : GlbTypexpr[Int32],
) -> GlbTypexpr[Int32] {
  let (count, vars) = count_vars
  let get_var = (id : Int32) => {
    match vars.val.get(id) {
      Some(n) => n
      None => {
        guard env.env_opn else {
          abort("Tac2typing_env.normalize: assertion failed")
        }
        let n = GTypVar(count.val)
        count.val += 1
        vars.val = vars.val.insert(id, n)
        n
      }
    }
  }
  fn subst(id : Int32) -> GlbTypexpr[Int32] {
    match t2tenv_uf_find(id, env.env_cst) {
      (id, None) => get_var(id)
      (_, Some(t)) => typing_env_subst_type(subst, t)
    }
  }

  typing_env_subst_type(subst, t)
}

///|
/// [Occur]
priv suberror T2tenvOccur

///|
/// [occur_check env id t]
fn t2tenv_occur_check(
  env : TypingEnv,
  id : Int32,
  t : GlbTypexpr[Int32],
) -> Unit raise {
  match kind(env, t) {
    GTypVar(id_) => if id == id_ { raise T2tenvOccur }
    GTypArrow(t1, t2) => {
      t2tenv_occur_check(env, id, t1)
      t2tenv_occur_check(env, id, t2)
    }
    GTypRef(_, tl) => tl.each(t => t2tenv_occur_check(env, id, t))
  }
}

///|
/// [CannotUnify]
pub suberror CannotUnify {
  CannotUnify(GlbTypexpr[Int32], GlbTypexpr[Int32])
}

///|
/// [unify_var env id t]
fn t2tenv_unify_var(
  env : TypingEnv,
  id : Int32,
  t : GlbTypexpr[Int32],
) -> Unit raise {
  match kind(env, t) {
    GTypVar(id_) => if id != id_ { t2tenv_uf_union(id, id_, env.env_cst) }
    GTypArrow(_) | GTypRef(_) => {
      t2tenv_occur_check(env, id, t) catch {
        T2tenvOccur => raise CannotUnify(GTypVar(id), t)
        e => raise e
      }
      t2tenv_uf_set(id, t, env.env_cst)
    }
  }
}

///|
/// [eq_or_tuple eq t1 t2]
pub fn[A, B] eq_or_tuple(
  eq : (A, B) -> Bool raise?,
  t1 : OrTuple[A],
  t2 : OrTuple[B],
) -> Bool raise? {
  match (t1, t2) {
    (Tuple(n1), Tuple(n2)) => n1 == n2
    (Other(o1), Other(o2)) => eq(o1, o2)
    _ => false
  }
}

///|
/// [unify0 env t1 t2]: raises [CannotUnify].
pub fn unify0(
  env : TypingEnv,
  t1 : GlbTypexpr[Int32],
  t2 : GlbTypexpr[Int32],
) -> Unit raise {
  // [match kind env t1, kind env t2 with]: the scrutinee of a match on a
  // tuple is evaluated from the left
  let k1 = kind(env, t1)
  let k2 = kind(env, t2)
  match (k1, k2) {
    (GTypVar(id), _) => t2tenv_unify_var(env, id, t2)
    (_, GTypVar(id)) => t2tenv_unify_var(env, id, t1)
    (GTypArrow(t1, u1), GTypArrow(t2, u2)) => {
      unify0(env, t1, t2)
      unify0(env, u1, u2)
    }
    (GTypRef(kn1, tl1), GTypRef(kn2, tl2)) =>
      if eq_or_tuple((a : @kernel.KerName, b) => a == b, kn1, kn2) {
        // [List.iter2]: in lockstep, [Invalid_argument] when one list ends
        // before the other
        for l1 = tl1, l2 = tl2 {
          match (l1, l2) {
            (Empty, Empty) => break
            (More(a1, tail=l1), More(a2, tail=l2)) => {
              unify0(env, a1, a2)
              continue l1, l2
            }
            _ => raise @clib.InvalidArgument("List.iter2")
          }
        }
      } else {
        raise CannotUnify(t1, t2)
      }
    _ => raise CannotUnify(t1, t2)
  }
}

///|
/// [unify ?loc env t1 t2]: raises a user error (or accumulates it).
pub fn typing_env_unify(
  loc? : @lib.Loc,
  env : TypingEnv,
  t1 : GlbTypexpr[Int32],
  t2 : GlbTypexpr[Int32],
) -> Unit raise {
  unify0(env, t1, t2) catch {
    CannotUnify(_) =>
      add_error(
        env,
        loc?,
        @lib.str("This expression has type") +
        @lib.spc() +
        typing_env_pr_glbtype(env, t1) +
        @lib.spc() +
        @lib.str("but an expression was expected of type") +
        @lib.spc() +
        typing_env_pr_glbtype(env, t2),
      )
    e => raise e
  }
}

///|
/// [unify_arrow ?loc env ft args]
pub fn unify_arrow(
  loc? : @lib.Loc,
  env : TypingEnv,
  ft : GlbTypexpr[Int32],
  args : @list.List[(@lib.Loc?, GlbTypexpr[Int32])],
) -> GlbTypexpr[Int32] raise {
  let ft0 = ft
  fn iter(
    ft : GlbTypexpr[Int32],
    args : @list.List[(@lib.Loc?, GlbTypexpr[Int32])],
    is_fun : Bool,
  ) -> GlbTypexpr[Int32] raise {
    match (kind(env, ft), args) {
      (t, Empty) => t
      (GTypArrow(t1, ft), More((loc, t2), tail=args)) => {
        typing_env_unify(loc?, env, t2, t1)
        iter(ft, args, true)
      }
      (GTypVar(id), More((_, t), tail=args)) => {
        let ft = GTypVar(fresh_id(env))
        typing_env_unify(loc?, env, GTypVar(id), GTypArrow(t, ft))
        iter(ft, args, true)
      }
      (GTypRef(_), More(_)) => {
        if is_fun {
          add_error(
            env,
            loc?,
            @lib.str("This function has type") +
            @lib.spc() +
            typing_env_pr_glbtype(env, ft0) +
            @lib.spc() +
            @lib.str("and is applied to too many arguments"),
          )
        } else {
          add_error(
            env,
            loc?,
            @lib.str("This expression has type") +
            @lib.spc() +
            typing_env_pr_glbtype(env, ft0) +
            @lib.spc() +
            @lib.str("and is not a function"),
          )
        }
        GTypVar(fresh_id(env))
      }
    }
  }

  iter(ft, args, false)
}

///|
/// [fv_type f t accu]
fn[A, B] t2tenv_fv_type(f : (A, B) -> B, t : GlbTypexpr[A], accu : B) -> B {
  match t {
    GTypVar(id) => f(id, accu)
    GTypArrow(t1, t2) => t2tenv_fv_type(f, t1, t2tenv_fv_type(f, t2, accu))
    GTypRef(_, tl) =>
      tl.fold(init=accu, (accu, t) => t2tenv_fv_type(f, t, accu))
  }
}

///|
/// [fv_env env]
fn t2tenv_fv_env(env : TypingEnv) -> @sorted_set.SortedSet[Int32] {
  fn f(
    id : Int32,
    accu : @sorted_set.SortedSet[Int32],
  ) -> @sorted_set.SortedSet[Int32] {
    match t2tenv_uf_find(id, env.env_cst) {
      (id, None) => accu.insert(id)
      (_, Some(t)) => t2tenv_fv_type(f, t, accu)
    }
  }

  let fv_var = env.env_var.fold(init=@sorted_set.SortedSet::empty(), (
    accu,
    _,
    v,
  ) => {
    let ((_, t), _) = v
    let fmix = (id : MixVar, accu) => {
      match id {
        LVar(_) => accu
        GVar(id) => f(id, accu)
      }
    }
    t2tenv_fv_type(fmix, t, accu)
  })
  env.env_als.val.fold(init=fv_var, (accu, _, id) => f(id, accu))
}

///|
/// [abstract_var env t]
pub fn abstract_var(env : TypingEnv, t : GlbTypexpr[Int32]) -> MixTypeScheme {
  let fv = t2tenv_fv_env(env)
  let count = Ref(0)
  let vars : Ref[@sorted_map.SortedMap[Int32, GlbTypexpr[MixVar]]] = Ref(
    @sorted_map.SortedMap::empty(),
  )
  fn subst(id : Int32) -> GlbTypexpr[MixVar] {
    let (id, t) = t2tenv_uf_find(id, env.env_cst)
    match t {
      None =>
        if fv.contains(id) {
          GTypVar(GVar(id))
        } else {
          match vars.val.get(id) {
            Some(v) => v
            None => {
              let n = count.val
              let v = GTypVar(LVar(n))
              count.val += 1
              vars.val = vars.val.insert(id, v)
              v
            }
          }
        }
      Some(t) => typing_env_subst_type(subst, t)
    }
  }

  let t = typing_env_subst_type(subst, t)
  (count.val, t)
}

///|
/// [monomorphic t]
pub fn monomorphic(t : GlbTypexpr[Int32]) -> MixTypeScheme {
  let subst = (id : Int32) => GTypVar(GVar(id))
  (0, typing_env_subst_type(subst, t))
}

///|
/// [polymorphic (n, t)]
pub fn polymorphic(t : (Int32, GlbTypexpr[Int32])) -> MixTypeScheme {
  let (n, t) = t
  let subst = (id : Int32) => GTypVar(LVar(id))
  (n, typing_env_subst_type(subst, t))
}
