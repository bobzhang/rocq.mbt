// Port of pretyping/libBinding.ml: a lightweight API for meta-programming,
// to traverse binders and either keep them or create new ones. Variables
// are referred to abstractly by access keys; the API is a reader monad on a
// state holding the environment, the names already used and a substitution
// from the former context of the term being traversed to the context of the
// term being created, threading an evar map.
//
// Deviations:
// * Module [State]: the type [State.state] is [LibBindingState], the monad
//   ['a State.t] is the function type [LibBindingT[A]]
//   ([(LibBindingState, EvarMap) -> (EvarMap, A) raise]: monadic
//   computations may raise, e.g. typing errors); [State.access_key] is
//   [AccessKey]. The [State] functions are static methods of
//   [LibBindingState] ([LibBindingState::get_env()], ...;
//   [return] is [LibBindingState::return_]), and the other functions of the
//   module are static methods of the namespace [LibBinding]
//   ([LibBinding::make_binder], ...) to avoid clashes with the many
//   pretyping functions of the same names.
// * [type freshness = Fresh | Old] is [Freshness]; [type binder = Lambda |
//   Prod] is [LibBindingBinder] with constructors [BinderLambda] /
//   [BinderProd] (so as not to shadow the kernel term constructors in the
//   package); [naming_scheme] is [NamingScheme].
// * The higher-order map arguments ([fid], [fleft], ...) are uncurried:
//   [m : ((Constr) -> Constr, A) -> B].
// * [Typing.checked_appvect] / [Typing.check_actual_type] are forward
//   references (Typing is ported by another agent).
// * List-index failures ([List.nth], [List.map2]) on invalid keys abort.
// * Rel contexts are [@kernel.RelContext] (most recent declaration first, as
//   OCaml lists); key lists are [@list.List[AccessKey]].

///|
/// [_dbg]: registers the debug flag "API" (unused upstream as well).
let lib_binding_dbg : @lib.CDebugT = @lib.CDebug::create(name="API") catch {
  _ => abort("CDebug.create API")
}

///|
/// [State.state]
pub struct LibBindingState {
  env : @kernel.Env
  names : @engine.Fresh
  subst : @kernel.Lift
}

///|
/// ['a State.t]
pub type LibBindingT[A] = (LibBindingState, @engine.EvarMap) -> (
  @engine.EvarMap,
  A,
) raise

///|
/// [State.access_key]
#derive(Eq, Debug)
pub struct AccessKey(Int32)

// Monad -----------------------------------------------------------------------

///|
/// [State.return]
pub fn[A] LibBindingState::return_(c : A) -> LibBindingT[A] {
  (_, sigma) => (sigma, c)
}

///|
/// [State.bind]
pub fn[A, B] LibBindingState::bind(
  x : LibBindingT[A],
  f : (A) -> LibBindingT[B],
) -> LibBindingT[B] {
  (s, sigma) => {
    let (sigma, a) = x(s, sigma)
    f(a)(s, sigma)
  }
}

///|
/// [State.map]
pub fn[A, B] LibBindingState::map(
  f : (A) -> B,
  t : LibBindingT[A],
) -> LibBindingT[B] {
  (s, sigma) => {
    let (sigma, a) = t(s, sigma)
    (sigma, f(a))
  }
}

///|
/// [State.run_state]
pub fn[A] LibBindingState::run_state(
  s : LibBindingState,
  sigma : @engine.EvarMap,
  t : LibBindingT[A],
) -> (@engine.EvarMap, A) raise {
  t(s, sigma)
}

///|
/// [State.run]
pub fn[A] LibBindingState::run(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : LibBindingT[A],
) -> (@engine.EvarMap, A) raise {
  let s : LibBindingState = {
    env,
    names: @engine.Fresh::of_list(
      @engine.ids_of_rel_context(env.rel_context()).to_array(),
    ),
    subst: @kernel.el_id,
  }
  t(s, sigma)
}

// Access the current state ----------------------------------------------------

///|
/// [State.get_env]
pub fn LibBindingState::get_env() -> LibBindingT[@kernel.Env] {
  (s, sigma) => (sigma, s.env)
}

///|
/// [State.get_sigma]
pub fn LibBindingState::get_sigma() -> LibBindingT[@engine.EvarMap] {
  (_, sigma) => (sigma, sigma)
}

///|
/// [State.get_names]
pub fn LibBindingState::get_names() -> LibBindingT[@engine.Fresh] {
  (s, sigma) => (sigma, s.names)
}

///|
/// [State.get_state]
pub fn LibBindingState::get_state() -> LibBindingT[LibBindingState] {
  (s, sigma) => (sigma, s)
}

///|
fn lib_binding_context(s : LibBindingState) -> @kernel.RelContext {
  @engine.of_rel_context(s.env.rel_context())
}

///|
/// [State.get_context]
pub fn LibBindingState::get_context() -> LibBindingT[@kernel.RelContext] {
  (s, sigma) => (sigma, lib_binding_context(s))
}

// Weaken functions from the former context to the new context ---------------

///|
/// [State.weaken c]: weakens a term of the former context by applying
/// [state.subst].
pub fn LibBindingState::weaken(
  c : @kernel.Constr,
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => (sigma, @engine.Vars::exliftn(s.subst, c))
}

///|
/// [State.weaken_rel decl]
pub fn LibBindingState::weaken_rel(
  decl : @kernel.RelDecl,
) -> LibBindingT[@kernel.RelDecl] {
  (s, sigma) => (sigma, decl.map(t => @engine.Vars::exliftn(s.subst, t)))
}

///|
/// [State.weaken_context cxt]
pub fn LibBindingState::weaken_context(
  cxt : @kernel.RelContext,
) -> LibBindingT[@kernel.RelContext] {
  (s, sigma) => {
    let nb_cxt = cxt.decls.length()
    let wcxt = cxt.decls.mapi((i, x) => {
      let n = nb_cxt - i - 1
      let weak = x => @engine.Vars::exliftn(@kernel.el_liftn(n, s.subst), x)
      match x {
        LocalAssum(na, ty) => @kernel.RelDecl::LocalAssum(na, weak(ty))
        LocalDef(na, bd, ty) => LocalDef(na, weak(bd), weak(ty))
      }
    })
    (sigma, { decls: wcxt, })
  }
}

// Access keys -----------------------------------------------------------------

///|
fn lib_binding_fresh_key(s : LibBindingState) -> AccessKey {
  AccessKey(lib_binding_context(s).decls.length())
}

///|
/// [State.make_key i]
pub fn LibBindingState::make_key(i : Int32) -> LibBindingT[AccessKey] {
  (s, sigma) => (sigma, AccessKey(lib_binding_context(s).decls.length() - i))
}

// Push functions --------------------------------------------------------------

///|
fn lib_binding_add_names(
  names : @engine.Fresh,
  decl : @kernel.RelDecl,
) -> @engine.Fresh {
  match decl.name() {
    Anonymous => names
    Name(id) => names.add(id)
  }
}

///|
/// [State.push_old_rel decl]: adds a former declaration; returns the new
/// state and the access key of the declaration.
pub fn LibBindingState::push_old_rel(
  decl : @kernel.RelDecl,
) -> LibBindingT[(LibBindingState, AccessKey)] {
  (s, sigma) => {
    let s1 : LibBindingState = {
      env: @engine.push_rel(decl, s.env),
      names: lib_binding_add_names(s.names, decl),
      subst: @kernel.el_lift(s.subst),
    }
    (sigma, (s1, lib_binding_fresh_key(s)))
  }
}

///|
/// [State.push_fresh_rel decl]: adds a new declaration; returns the new
/// state and the access key of the declaration.
pub fn LibBindingState::push_fresh_rel(
  decl : @kernel.RelDecl,
) -> LibBindingT[(LibBindingState, AccessKey)] {
  (s, sigma) => {
    let s1 : LibBindingState = {
      env: @engine.push_rel(decl, s.env),
      names: lib_binding_add_names(s.names, decl),
      subst: @kernel.el_shft(1, @kernel.el_lift(s.subst)),
    }
    (sigma, (s1, lib_binding_fresh_key(s)))
  }
}

// Access functions ------------------------------------------------------------

///|
fn[A] lib_binding_nth(l : @list.List[A], n : Int32) -> A {
  match l.nth(n) {
    Some(x) => x
    None => abort("LibBinding: List.nth")
  }
}

///|
/// [get_X key] for a projection [f] of the declaration.
fn[X] lib_binding_get_x(
  f : (Int32, @kernel.RelDecl) -> X,
  key : AccessKey,
  s : LibBindingState,
) -> X {
  let ctx = lib_binding_context(s).decls
  let AccessKey(key) = key
  let n1 = ctx.length() - key - 1
  let decl = lib_binding_nth(ctx, n1).map(c => @kernel.lift(n1, c))
  f(n1, decl)
}

///|
fn lib_binding_get_sdecl_term(n : Int32, d : @kernel.RelDecl) -> @kernel.Constr {
  match d.get_value() {
    Some(tm) => @kernel.lift(1, tm)
    None => @engine.mk_rel(1 + n)
  }
}

///|
fn lib_binding_get_sdecl_type(
  _n : Int32,
  d : @kernel.RelDecl,
) -> @kernel.Constr {
  @kernel.lift(1, d.get_type())
}

///|
fn lib_binding_get_sdecl_aname(
  _n : Int32,
  d : @kernel.RelDecl,
) -> @kernel.BinderAnnot {
  d.annot()
}

///|
/// [State.get_term key]: the de Bruijn variable of [key].
pub fn LibBindingState::get_term(
  key : AccessKey,
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => (sigma, lib_binding_get_x(lib_binding_get_sdecl_term, key, s))
}

///|
/// [State.geti_term keys i]
pub fn LibBindingState::geti_term(
  keys : @list.List[AccessKey],
  pos_key : Int32,
) -> LibBindingT[@kernel.Constr] {
  LibBindingState::get_term(lib_binding_nth(keys, pos_key))
}

///|
/// [State.getij_term keyss i j]
pub fn LibBindingState::getij_term(
  keyss : @list.List[@list.List[AccessKey]],
  pos_k1 : Int32,
  pos_k2 : Int32,
) -> LibBindingT[@kernel.Constr] {
  LibBindingState::get_term(
    lib_binding_nth(lib_binding_nth(keyss, pos_k1), pos_k2),
  )
}

///|
/// [State.get_terms keys]
pub fn LibBindingState::get_terms(
  keys : @list.List[AccessKey],
) -> LibBindingT[Array[@kernel.Constr]] {
  (s, sigma) => {
    (
      sigma,
      keys
      .map(key => lib_binding_get_x(lib_binding_get_sdecl_term, key, s))
      .to_array(),
    )
  }
}

///|
/// [State.get_type key]: the type of the variable of [key].
pub fn LibBindingState::get_type(
  key : AccessKey,
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => (sigma, lib_binding_get_x(lib_binding_get_sdecl_type, key, s))
}

///|
/// [State.geti_type keys i]
pub fn LibBindingState::geti_type(
  keys : @list.List[AccessKey],
  pos_key : Int32,
) -> LibBindingT[@kernel.Constr] {
  LibBindingState::get_type(lib_binding_nth(keys, pos_key))
}

///|
/// [State.getij_type keyss i j]
pub fn LibBindingState::getij_type(
  keyss : @list.List[@list.List[AccessKey]],
  pos_k1 : Int32,
  pos_k2 : Int32,
) -> LibBindingT[@kernel.Constr] {
  LibBindingState::get_type(
    lib_binding_nth(lib_binding_nth(keyss, pos_k1), pos_k2),
  )
}

///|
/// [State.get_types keys]
pub fn LibBindingState::get_types(
  keys : @list.List[AccessKey],
) -> LibBindingT[Array[@kernel.Constr]] {
  (s, sigma) => {
    (
      sigma,
      keys
      .map(key => lib_binding_get_x(lib_binding_get_sdecl_type, key, s))
      .to_array(),
    )
  }
}

///|
/// [State.get_aname key]: the binder annotation of the variable of [key].
pub fn LibBindingState::get_aname(
  key : AccessKey,
) -> LibBindingT[@kernel.BinderAnnot] {
  (s, sigma) => (sigma, lib_binding_get_x(lib_binding_get_sdecl_aname, key, s))
}

///|
/// [State.geti_aname keys i]
pub fn LibBindingState::geti_aname(
  keys : @list.List[AccessKey],
  pos_key : Int32,
) -> LibBindingT[@kernel.BinderAnnot] {
  LibBindingState::get_aname(lib_binding_nth(keys, pos_key))
}

///|
/// [State.getij_aname keyss i j]
pub fn LibBindingState::getij_aname(
  keyss : @list.List[@list.List[AccessKey]],
  pos_k1 : Int32,
  pos_k2 : Int32,
) -> LibBindingT[@kernel.BinderAnnot] {
  LibBindingState::get_aname(
    lib_binding_nth(lib_binding_nth(keyss, pos_k1), pos_k2),
  )
}

///|
/// [State.get_anames keys]
pub fn LibBindingState::get_anames(
  keys : @list.List[AccessKey],
) -> LibBindingT[Array[@kernel.BinderAnnot]] {
  (s, sigma) => {
    (
      sigma,
      keys
      .map(key => lib_binding_get_x(lib_binding_get_sdecl_aname, key, s))
      .to_array(),
    )
  }
}

///|
/// [State.check_key_in k keys]: the position of the key [make_key k] in
/// [keys], if any.
pub fn LibBindingState::check_key_in(
  k : Int32,
  keys : @list.List[AccessKey],
) -> LibBindingT[Int32?] {
  (s, sigma) => {
    let (sigma, k) = LibBindingState::make_key(k)(s, sigma)
    (sigma, keys.find_index(key => k == key))
  }
}

// Monadic maps ----------------------------------------------------------------

///|
/// [State.list_mapi f l]
pub fn[A, B] LibBindingState::list_mapi(
  f : (Int32, A) -> LibBindingT[B],
  l : @list.List[A],
) -> LibBindingT[@list.List[B]] {
  (s, sigma) => {
    let mut sigma = sigma
    let acc = []
    for i, a in l {
      let (sigma1, t) = f(i, a)(s, sigma)
      sigma = sigma1
      acc.push(t)
    }
    (sigma, @list.List(acc))
  }
}

///|
/// [State.list_map2i f la lb]
pub fn[A, B, C] LibBindingState::list_map2i(
  f : (Int32, A, B) -> LibBindingT[C],
  la : @list.List[A],
  lb : @list.List[B],
) -> LibBindingT[@list.List[C]] {
  (s, sigma) => {
    if la.length() != lb.length() {
      abort("LibBinding.State.list_map2i: assert false")
    }
    let mut sigma = sigma
    let acc = []
    for i, ab in la.zip(lb) {
      let (sigma1, t) = f(i, ab.0, ab.1)(s, sigma)
      sigma = sigma1
      acc.push(t)
    }
    (sigma, @list.List(acc))
  }
}

///|
/// [State.array_mapi f ar]
pub fn[A, B] LibBindingState::array_mapi(
  f : (Int32, A) -> LibBindingT[B],
  ar : Array[A],
) -> LibBindingT[Array[B]] {
  (s, sigma) => {
    let mut sigma = sigma
    let r = []
    for i, a in ar {
      let (sigma1, x) = f(i, a)(s, sigma)
      sigma = sigma1
      r.push(x)
    }
    (sigma, r)
  }
}

///|
/// [State.array_map2i f ar1 ar2]
pub fn[A, B, C] LibBindingState::array_map2i(
  f : (Int32, A, B) -> LibBindingT[C],
  ar1 : Array[A],
  ar2 : Array[B],
) -> LibBindingT[Array[C]] {
  (s, sigma) => {
    let mut sigma = sigma
    let r = []
    for i, a in ar1 {
      let (sigma1, x) = f(i, a, ar2[i])(s, sigma)
      sigma = sigma1
      r.push(x)
    }
    (sigma, r)
  }
}

// Naming schemes --------------------------------------------------------------

///|
/// [naming_scheme]
pub type NamingScheme = (@kernel.RelDecl) -> LibBindingT[@kernel.RelDecl]

///|
/// Namespace of the [LibBinding] functions outside [State].
pub enum LibBinding {}

///|
fn lib_binding_set_name(
  na : @kernel.Name,
  decl : @kernel.RelDecl,
) -> @kernel.RelDecl {
  match decl {
    LocalAssum(x, t) => LocalAssum({ ..x, name: na, }, t)
    LocalDef(x, b, t) => LocalDef({ ..x, name: na, }, b, t)
  }
}

///|
/// [naming_id]: keeps naming as is, including [Anonymous].
pub fn LibBinding::naming_id(
  decl : @kernel.RelDecl,
) -> LibBindingT[@kernel.RelDecl] {
  LibBindingState::return_(decl)
}

///|
/// [naming_hd]: names the binder using the head of the declaration's type
/// if it is [Anonymous].
pub fn LibBinding::naming_hd(
  decl : @kernel.RelDecl,
) -> LibBindingT[@kernel.RelDecl] {
  (s, sigma) => {
    let name_or_hd = @engine.named_hd(
      s.env,
      sigma,
      decl.get_type(),
      decl.name(),
    )
    (sigma, lib_binding_set_name(name_or_hd, decl))
  }
}

///|
/// [naming_hd_dep dep]
pub fn LibBinding::naming_hd_dep(dep : Bool) -> NamingScheme {
  if dep {
    LibBinding::naming_hd
  } else {
    LibBinding::naming_id
  }
}

///|
/// [naming_hd_fresh]: uses the next fresh name available, using the head of
/// the declaration's type if it is [Anonymous].
pub fn LibBinding::naming_hd_fresh(
  decl : @kernel.RelDecl,
) -> LibBindingT[@kernel.RelDecl] {
  (s, sigma) => {
    let id = @engine.id_of_name_using_hdchar(
      s.env,
      sigma,
      decl.get_type(),
      decl.name(),
    )
    let id = @engine.mangle_id(id)
    let (id, _) = s.names.fresh(id)
    (sigma, lib_binding_set_name(Name(id), decl))
  }
}

///|
/// [naming_hd_fresh_dep dep]
pub fn LibBinding::naming_hd_fresh_dep(dep : Bool) -> NamingScheme {
  if dep {
    LibBinding::naming_hd_fresh
  } else {
    LibBinding::naming_id
  }
}

// Fold functions --------------------------------------------------------------

///|
/// [fold_right_state f l tp t]: iterates a function creating binders;
/// [f] says which keys to save.
pub fn[A, B, C, D] LibBinding::fold_right_state(
  f : (C, @list.List[B]) -> @list.List[B],
  l : @list.List[A],
  tp : (Int32, A, (C) -> LibBindingT[D]) -> LibBindingT[D],
  t : (@list.List[B]) -> LibBindingT[D],
) -> LibBindingT[D] {
  fn aux(ids1 : @list.List[B], i : Int32, l : @list.List[A]) -> LibBindingT[D] {
    match l {
      Empty => t(ids1.rev())
      More(a, tail=l) => tp(i, a, id1 => aux(f(id1, ids1), i + 1, l))
    }
  }

  aux(@list.List([]), 0, l)
}

///|
/// [fold_left_state f l tp t]
pub fn[A, B, C, D] LibBinding::fold_left_state(
  f : (C, @list.List[B]) -> @list.List[B],
  l : @list.List[A],
  tp : (Int32, A, (C) -> LibBindingT[D]) -> LibBindingT[D],
  t : (@list.List[B]) -> LibBindingT[D],
) -> LibBindingT[D] {
  LibBinding::fold_right_state(f, l.rev(), tp, t)
}

///|
/// [fold_right_state_3 f l tp t]
pub fn[A, B, C, D] LibBinding::fold_right_state_3(
  f : (C, @list.List[B]) -> @list.List[B],
  l : @list.List[A],
  tp : (Int32, A, ((C, C, C)) -> LibBindingT[D]) -> LibBindingT[D],
  t : ((@list.List[B], @list.List[B], @list.List[B])) -> LibBindingT[D],
) -> LibBindingT[D] {
  fn aux(
    ids1 : @list.List[B],
    ids2 : @list.List[B],
    ids3 : @list.List[B],
    i : Int32,
    l : @list.List[A],
  ) -> LibBindingT[D] {
    match l {
      Empty => t((ids1.rev(), ids2.rev(), ids3.rev()))
      More(a, tail=l) =>
        tp(i, a, ids => {
          let (id1, id2, id3) = ids
          aux(f(id1, ids1), f(id2, ids2), f(id3, ids3), i + 1, l)
        })
    }
  }

  aux(@list.List([]), @list.List([]), @list.List([]), 0, l)
}

///|
/// [fold_left_state_3 f l tp cc]
pub fn[A, B, C, D] LibBinding::fold_left_state_3(
  f : (C, @list.List[B]) -> @list.List[B],
  l : @list.List[A],
  tp : (Int32, A, ((C, C, C)) -> LibBindingT[D]) -> LibBindingT[D],
  cc : ((@list.List[B], @list.List[B], @list.List[B])) -> LibBindingT[D],
) -> LibBindingT[D] {
  LibBinding::fold_right_state_3(f, l.rev(), tp, cc)
}

// Operations ------------------------------------------------------------------

///|
/// [ind_relevance ind u]
pub fn LibBinding::ind_relevance(
  ind : @kernel.OneInductiveBody,
  u : @kernel.Instance,
) -> LibBindingT[@kernel.Relevance] {
  (_, sigma) => {
    (
      sigma,
      @kernel.relevance_of_ind_body(ind, @engine.EInstance::kind(sigma, u)),
    )
  }
}

///|
/// [whd_decompose_prod_decls t]
pub fn LibBinding::whd_decompose_prod_decls(
  t : @kernel.Constr,
) -> LibBindingT[(@kernel.RelContext, @kernel.Constr)] {
  (s, sigma) => (sigma, whd_decompose_prod_decls(s.env, sigma, t))
}

///|
/// [decompose_lambda_decls t]
pub fn LibBinding::decompose_lambda_decls(
  t : @kernel.Constr,
) -> LibBindingT[(@kernel.RelContext, @kernel.Constr)] {
  (_, sigma) => (sigma, @engine.decompose_lambda_decls(sigma, t))
}

///|
/// [decompose_app t]
pub fn LibBinding::decompose_app(
  t : @kernel.Constr,
) -> LibBindingT[(@kernel.Constr, Array[@kernel.Constr])] {
  (_, sigma) => (sigma, @engine.decompose_app_e(sigma, t))
}

///|
/// [eta_expand_instantiation inst ctxt]
pub fn LibBinding::eta_expand_instantiation(
  inst : Array[@kernel.Constr],
  ctxt : @kernel.RelContext,
) -> LibBindingT[Array[@kernel.Constr]] {
  (s, sigma) => (sigma, eta_expand_instantiation(s.env, sigma, inst, ctxt))
}

///|
/// [fresh_global ref]
pub fn LibBinding::fresh_global(
  ref_ : @kernel.GlobRef,
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => sigma.fresh_global(s.env, ref_)
}

///|
/// [fresh_inductive_instance ind]
pub fn LibBinding::fresh_inductive_instance(
  ind : @kernel.Inductive,
) -> LibBindingT[@kernel.Instance] {
  (s, sigma) => {
    let (sigma, (_, u)) = sigma.fresh_inductive_instance(s.env, ind)
    (sigma, u)
  }
}

///|
/// [fresh_sort_ql ?sort_rigid ?name r]
pub fn LibBinding::fresh_sort_ql(
  sort_rigid? : Bool,
  name? : String,
  r : @engine.Rigid,
) -> LibBindingT[(@kernel.QVar, @kernel.Universe)] {
  (_, sigma) => {
    let (sigma, q, u) = sigma.new_sort_info(sort_rigid?, name?, r)
    (sigma, (q, u))
  }
}

///|
/// [new_univ_level_variable ?name r]
pub fn LibBinding::new_univ_level_variable(
  name? : String,
  r : @engine.Rigid,
) -> LibBindingT[@kernel.Level] {
  (_, sigma) => sigma.new_univ_level_variable(name?, r)
}

///|
/// [typing_checked_appvect f xs]
pub fn LibBinding::typing_checked_appvect(
  f : @kernel.Constr,
  xs : Array[@kernel.Constr],
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => checked_appvect(s.env, sigma, f, xs)
}

///|
/// [typing_check_actual_type jud ty]
pub fn LibBinding::typing_check_actual_type(
  jud : @kernel.Judgment,
  ty : @kernel.Constr,
) -> LibBindingT[Unit] {
  (s, sigma) => (check_actual_type(s.env, sigma, jud, ty), ())
}

///|
/// [retyping_sort_of t]
pub fn LibBinding::retyping_sort_of(
  t : @kernel.Constr,
) -> LibBindingT[@kernel.Sort] {
  (s, sigma) => (sigma, get_sort_of(s.env, sigma, t))
}

///|
/// [retyping_judgment_of tm]
pub fn LibBinding::retyping_judgment_of(
  tm : @kernel.Constr,
) -> LibBindingT[@kernel.Judgment] {
  (s, sigma) => (sigma, get_judgment_of(s.env, sigma, tm))
}

///|
/// [print_term dbg s t]
pub fn LibBinding::print_term(
  dbg : @lib.CDebugT,
  str : String,
  t : @kernel.Constr,
) -> LibBindingT[Unit] {
  (s, sigma) => {
    let env = s.env
    (
      sigma,
      dbg(() => {
        @lib.str(str) + @engine.Internal::print_constr_env(env, sigma, t)
      }),
    )
  }
}

///|
/// [print_current_context dbg s]
pub fn LibBinding::print_current_context(
  dbg : @lib.CDebugT,
  str : String,
) -> LibBindingT[Unit] {
  (s, sigma) => {
    let env = s.env
    (
      sigma,
      dbg(() => @lib.str(str) + @engine.Internal::print_rel_context(env, sigma)),
    )
  }
}

// Make binders ----------------------------------------------------------------

///|
/// [freshness]: status of the variable to bind.
#derive(Eq, Debug)
pub(all) enum Freshness {
  Fresh
  Old
}

///|
/// [binder]: which binders to bind ([Lambda] / [Prod]).
#derive(Eq, Debug)
pub(all) enum LibBindingBinder {
  BinderLambda
  BinderProd
}

///|
fn lib_binding_wrap_binder(
  b : LibBindingBinder,
) -> (@kernel.RelDecl) -> (@kernel.Constr) -> @kernel.Constr {
  match b {
    BinderLambda => decl => c => @engine.mk_lambda_or_letin(decl, c)
    BinderProd => decl => c => @engine.mk_prod_or_letin(decl, c)
  }
}

///|
fn[F, A, B] lib_binding_wrap_decl(
  map : (F, A) -> B,
  f : (@kernel.RelDecl) -> F,
  fresh : Freshness,
  naming_scheme : NamingScheme,
  decl : @kernel.RelDecl,
  cc : (AccessKey) -> LibBindingT[A],
) -> LibBindingT[B] {
  (s, sigma) => {
    match fresh {
      Fresh => {
        let (sigma, decl) = naming_scheme(decl)(s, sigma)
        let (sigma, (s1, k)) = LibBindingState::push_fresh_rel(decl)(s, sigma)
        let (sigma, v) = cc(k)(s1, sigma)
        (sigma, map(f(decl), v))
      }
      Old => {
        let (sigma, decl) = LibBindingState::weaken_rel(decl)(s, sigma)
        let (sigma, decl) = naming_scheme(decl)(s, sigma)
        let (sigma, (s1, k)) = LibBindingState::push_old_rel(decl)(s, sigma)
        let (sigma, v) = cc(k)(s1, sigma)
        (sigma, map(f(decl), v))
      }
    }
  }
}

///|
/// [fid f x]
pub fn[A, B] LibBinding::fid(f : (A) -> B, x : A) -> B {
  f(x)
}

///|
/// [fleft f (a, b)]
pub fn[A, B, C] LibBinding::fleft(f : (A) -> B, p : (A, C)) -> (B, C) {
  (f(p.0), p.1)
}

///|
/// [fright f (a, b)]
pub fn[A, B, C] LibBinding::fright(f : (A) -> B, p : (C, A)) -> (C, B) {
  (p.0, f(p.1))
}

///|
/// [fopt f x]
pub fn[A, B] LibBinding::fopt(f : (A) -> B, x : A?) -> B? {
  x.map(f)
}

///|
/// [fropt f x]
pub fn[A, B, C] LibBinding::fropt(f : (A) -> B, x : (C, A)?) -> (C, B)? {
  x.map(p => (p.0, f(p.1)))
}

///|
/// [add_decl fresh naming_scheme decl cc]: adds a declaration to the state
/// for a body defined in the updated state.
pub fn[A] LibBinding::add_decl(
  fresh : Freshness,
  naming_scheme : NamingScheme,
  decl : @kernel.RelDecl,
  cc : (AccessKey) -> LibBindingT[A],
) -> LibBindingT[A] {
  lib_binding_wrap_decl(
    (g : (A) -> A, x : A) => g(x),
    _ => (x : A) => x,
    fresh,
    naming_scheme,
    decl,
    cc,
  )
}

///|
/// [build_binder m binder fresh naming_scheme decl cc]: binds a declaration
/// with [binder] or [LetIn], for a body defined in the updated state.
pub fn[A, B] LibBinding::build_binder(
  m : ((@kernel.Constr) -> @kernel.Constr, A) -> B,
  binder : LibBindingBinder,
  fresh : Freshness,
  naming_scheme : NamingScheme,
  decl : @kernel.RelDecl,
  cc : (AccessKey) -> LibBindingT[A],
) -> LibBindingT[B] {
  lib_binding_wrap_decl(
    m,
    lib_binding_wrap_binder(binder),
    fresh,
    naming_scheme,
    decl,
    cc,
  )
}

///|
/// [make_binder m binder naming_scheme na ty cc]: creates a new binder.
pub fn[A, B] LibBinding::make_binder(
  m : ((@kernel.Constr) -> @kernel.Constr, A) -> B,
  binder : LibBindingBinder,
  naming_scheme : NamingScheme,
  na : @kernel.BinderAnnot,
  ty : @kernel.Constr,
  cc : (AccessKey) -> LibBindingT[A],
) -> LibBindingT[B] {
  LibBinding::build_binder(
    m,
    binder,
    Fresh,
    naming_scheme,
    LocalAssum(na, ty),
    cc,
  )
}

///|
/// [keep_binder m binder naming_scheme na ty cc]: keeps a former binder.
pub fn[A, B] LibBinding::keep_binder(
  m : ((@kernel.Constr) -> @kernel.Constr, A) -> B,
  binder : LibBindingBinder,
  naming_scheme : NamingScheme,
  na : @kernel.BinderAnnot,
  ty : @kernel.Constr,
  cc : (AccessKey) -> LibBindingT[A],
) -> LibBindingT[B] {
  LibBinding::build_binder(
    m,
    binder,
    Old,
    naming_scheme,
    LocalAssum(na, ty),
    cc,
  )
}

// Iterate binders ---------------------------------------------------------------

///|
/// [read_context_sep binder cxt]: separates variables and let-ins in
/// [key_vars] / [key_letins] / [key_both].
fn[D] lib_binding_read_context_sep(
  binder : (@kernel.RelDecl, (AccessKey) -> LibBindingT[D]) -> LibBindingT[D],
  cxt : @kernel.RelContext,
  cc : ((@list.List[AccessKey], @list.List[AccessKey], @list.List[AccessKey])) -> LibBindingT[
    D,
  ],
) -> LibBindingT[D] {
  LibBinding::fold_left_state_3(
    (x : @list.List[AccessKey], y : @list.List[AccessKey]) => x.concat(y),
    cxt.decls,
    (_, decl, cc) => {
      binder(decl, key => {
        match decl {
          LocalAssum(_) =>
            cc((@list.List([key]), @list.List([]), @list.List([key])))
          LocalDef(_) =>
            cc((@list.List([]), @list.List([key]), @list.List([key])))
        }
      })
    },
    cc,
  )
}

///|
fn[D] lib_binding_read_context_sep_forget(
  binder : (@kernel.RelDecl, (AccessKey) -> LibBindingT[D]) -> LibBindingT[D],
  cxt : @kernel.RelContext,
  cc : (@list.List[AccessKey]) -> LibBindingT[D],
) -> LibBindingT[D] {
  lib_binding_read_context_sep(binder, cxt, x => cc(x.0))
}

///|
/// [add_context fresh naming_scheme cxt cc]
pub fn[A] LibBinding::add_context(
  fresh : Freshness,
  naming_scheme : NamingScheme,
  cxt : @kernel.RelContext,
  cc : (@list.List[AccessKey]) -> LibBindingT[A],
) -> LibBindingT[A] {
  lib_binding_read_context_sep_forget(
    (decl, k) => LibBinding::add_decl(fresh, naming_scheme, decl, k),
    cxt,
    cc,
  )
}

///|
/// [add_context_sep fresh naming_scheme cxt cc]
pub fn[A] LibBinding::add_context_sep(
  fresh : Freshness,
  naming_scheme : NamingScheme,
  cxt : @kernel.RelContext,
  cc : ((@list.List[AccessKey], @list.List[AccessKey], @list.List[AccessKey])) -> LibBindingT[
    A,
  ],
) -> LibBindingT[A] {
  lib_binding_read_context_sep(
    (decl, k) => LibBinding::add_decl(fresh, naming_scheme, decl, k),
    cxt,
    cc,
  )
}

///|
/// [closure_context m binder fresh naming_scheme cxt cc]
pub fn[A] LibBinding::closure_context(
  m : ((@kernel.Constr) -> @kernel.Constr, A) -> A,
  binder : LibBindingBinder,
  fresh : Freshness,
  naming_scheme : NamingScheme,
  cxt : @kernel.RelContext,
  cc : (@list.List[AccessKey]) -> LibBindingT[A],
) -> LibBindingT[A] {
  lib_binding_read_context_sep_forget(
    (decl, k) => {
      LibBinding::build_binder(m, binder, fresh, naming_scheme, decl, k)
    },
    cxt,
    cc,
  )
}

///|
/// [closure_context_sep m binder fresh naming_scheme cxt cc]
pub fn[A] LibBinding::closure_context_sep(
  m : ((@kernel.Constr) -> @kernel.Constr, A) -> A,
  binder : LibBindingBinder,
  fresh : Freshness,
  naming_scheme : NamingScheme,
  cxt : @kernel.RelContext,
  cc : ((@list.List[AccessKey], @list.List[AccessKey], @list.List[AccessKey])) -> LibBindingT[
    A,
  ],
) -> LibBindingT[A] {
  lib_binding_read_context_sep(
    (decl, k) => {
      LibBinding::build_binder(m, binder, fresh, naming_scheme, decl, k)
    },
    cxt,
    cc,
  )
}

///|
/// [rebind m binder freshness naming_scheme ty cc]: decomposes [ty] as
/// [binder(s) local, hd], then rebinds it as [binder(s) local, binder hd,
/// cc].
pub fn[A] LibBinding::rebind(
  m : ((@kernel.Constr) -> @kernel.Constr, A) -> A,
  binder : LibBindingBinder,
  freshness : Freshness,
  naming_scheme : NamingScheme,
  ty : @kernel.Constr,
  cc : ((@list.List[AccessKey], AccessKey)) -> LibBindingT[A],
) -> LibBindingT[A] {
  (s, sigma) => {
    // decompose type, and rebind local variable
    let (sigma, (locs, hd)) = match binder {
      BinderProd => LibBinding::whd_decompose_prod_decls(ty)(s, sigma)
      BinderLambda => LibBinding::decompose_lambda_decls(ty)(s, sigma)
    }
    LibBinding::closure_context(m, binder, freshness, naming_scheme, locs, key_locs => {
      (s, sigma) => {
        // rebind the head
        let (sigma, sort) = LibBinding::retyping_sort_of(hd)(s, sigma)
        let rev_hd = @engine.ESorts::relevance_of_sort(sort)
        let name_hd = @kernel.BinderAnnot::make(Anonymous, rev_hd)
        LibBinding::build_binder(
          m,
          binder,
          freshness,
          naming_scheme,
          LocalAssum(name_hd, hd),
          key_hd => cc((key_locs, key_hd)),
        )(s, sigma)
      }
    })(s, sigma)
  }
}

///|
/// [read_by_decl cxt binder cc_letin cc_var cc]: goes through [cxt],
/// applies [binder] to each declaration, then [cc_letin] if it is a
/// [LetIn] and [cc_var] otherwise.
pub fn LibBinding::read_by_decl(
  cxt : @kernel.RelContext,
  binder : (@kernel.RelDecl, (AccessKey) -> LibBindingT[@kernel.Constr]) -> LibBindingT[
    @kernel.Constr,
  ],
  cc_letin : (
    Int32,
    AccessKey,
    (@list.List[AccessKey]) -> LibBindingT[@kernel.Constr],
  ) -> LibBindingT[@kernel.Constr],
  cc_var : (
    Int32,
    AccessKey,
    (@list.List[AccessKey]) -> LibBindingT[@kernel.Constr],
  ) -> LibBindingT[@kernel.Constr],
  cc : (@list.List[AccessKey]) -> LibBindingT[@kernel.Constr],
) -> LibBindingT[@kernel.Constr] {
  LibBinding::fold_left_state(
    (x : @list.List[AccessKey], y : @list.List[AccessKey]) => x.concat(y),
    cxt.decls,
    (pos_decl, decl, cc) => {
      binder(decl, key => {
        match decl {
          LocalDef(_) => cc_letin(pos_decl, key, cc)
          LocalAssum(_) => cc_var(pos_decl, key, cc)
        }
      })
    },
    cc,
  )
}

// Functions on inductives -------------------------------------------------------

///|
/// [get_args mib u (cxt, ty)]: the context of arguments and the return
/// indices of a constructor, out of [mind_nf_lc].
pub fn LibBinding::get_args(
  mib : @kernel.MutualInductiveBody,
  u : @kernel.Instance,
  ctor : (@kernel.RelContext, @kernel.Constr),
) -> LibBindingT[(@kernel.RelContext, Array[@kernel.Constr])] {
  (s, sigma) => {
    let (cxt, ty) = ctor
    let nb_params_letin = mib.mind_params_ctxt.decls.length()
    let rev_cxt = cxt.decls.rev()
    if rev_cxt.length() < nb_params_letin {
      abort("LibBinding.get_args: List.chop")
    }
    let args = rev_cxt.drop(nb_params_letin)
    let args = @engine.Vars::subst_instance_context(
      u,
      @engine.of_rel_context({ decls: args.rev(), }),
    )
    let (sigma, (_, xs)) = LibBinding::decompose_app(
      @engine.Vars::subst_instance_constr(u, ty),
    )(s, sigma)
    let indices = xs[mib.mind_nparams:].to_owned()
    (sigma, (args, indices))
  }
}

///|
/// [iterate_ctors mib ind u tp cc]: iterates a binding function to each
/// constructor of an inductive type.
pub fn[A, B] LibBinding::iterate_ctors(
  mib : @kernel.MutualInductiveBody,
  ind : @kernel.OneInductiveBody,
  u : @kernel.Instance,
  tp : (
    Int32,
    (@kernel.RelContext, Array[@kernel.Constr]),
    (A) -> LibBindingT[B],
  ) -> LibBindingT[B],
  cc : (@list.List[A]) -> LibBindingT[B],
) -> LibBindingT[B] {
  (s, sigma) => {
    let (sigma, ctors) = LibBindingState::array_mapi(
      (_, c) => LibBinding::get_args(mib, u, c),
      ind.mind_nf_lc,
    )(s, sigma)
    LibBinding::fold_right_state(
      (a, l) => l.prepend(a),
      @list.List(ctors),
      tp,
      cc,
    )(s, sigma)
  }
}

///|
/// [make_ind ((kn, pos_ind), u) key_uparams key_nuparams key_indices]
pub fn LibBinding::make_ind(
  indu : (@kernel.Inductive, @kernel.Instance),
  key_uparams : @list.List[AccessKey],
  key_nuparams : @list.List[AccessKey],
  key_indices : @list.List[AccessKey],
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => {
    let t_ind = @engine.mk_ind_u(indu.0, indu.1)
    let (sigma, inst_ind) = LibBindingState::get_terms(
      key_uparams.concat(key_nuparams).concat(key_indices),
    )(s, sigma)
    (sigma, @engine.mk_app_e(t_ind, inst_ind))
  }
}

///|
/// [make_cst ((kn, pos_ind), u) pos_ctor key_uparams key_nuparams args]
pub fn LibBinding::make_cst(
  indu : (@kernel.Inductive, @kernel.Instance),
  pos_ctor : Int32,
  key_uparams : @list.List[AccessKey],
  key_nuparams : @list.List[AccessKey],
  args : Array[@kernel.Constr],
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => {
    let t_cst = @engine.mk_construct_u(
      { ind: indu.0, idx: 1 + pos_ctor, },
      indu.1,
    )
    let (sigma, params) = LibBindingState::get_terms(
      key_uparams.concat(key_nuparams),
    )(s, sigma)
    (sigma, @engine.mk_app_e(t_cst, params + args))
  }
}

///|
/// [make_fix ind_bodies focus fix_rarg fix_name fix_type tmc]
pub fn[A] LibBinding::make_fix(
  ind_bodies : @list.List[A],
  focus : Int32,
  fix_rarg : (Int32, A) -> Int32,
  fix_name : (Int32, A) -> @kernel.BinderAnnot,
  fix_type : (Int32, A) -> LibBindingT[@kernel.Constr],
  tmc : ((@list.List[AccessKey], Int32, A)) -> LibBindingT[@kernel.Constr],
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => {
    // data fix
    let rargs = ind_bodies.mapi(fix_rarg)
    let fix_names = ind_bodies.mapi(fix_name)
    let (sigma, fix_types) = LibBindingState::list_mapi(fix_type, ind_bodies)(
      s, sigma,
    )
    // update context continuation
    let fix_context = fix_names
      .zip(fix_types)
      .mapi((i, nt) => @kernel.RelDecl::LocalAssum(nt.0, @kernel.lift(i, nt.1)))
      .rev()
    LibBinding::add_context(
      Fresh,
      LibBinding::naming_id,
      { decls: fix_context, },
      key_fix => {
        (s, sigma) => {
          let (sigma, fix_bodies) = LibBindingState::list_mapi(
            (pos_list, ind) => tmc((key_fix, pos_list, ind)),
            ind_bodies,
          )(s, sigma)
          // result
          (
            sigma,
            @engine.mk_fix({
              recindxs: rargs.to_array(),
              index: focus,
              decl: {
                names: fix_names.to_array(),
                types: fix_types.to_array(),
                bodies: fix_bodies.to_array(),
              },
            }),
          )
        }
      },
    )(s, sigma)
  }
}

///|
/// [get_indices indb u]: the indices of an inductive block, weakened in the
/// current context.
pub fn LibBinding::get_indices(
  indb : @kernel.OneInductiveBody,
  u : @kernel.Instance,
) -> LibBindingT[@kernel.RelContext] {
  let ctx = indb.mind_arity_ctxt
  if ctx.decls.length() < indb.mind_nrealdecls {
    abort("LibBinding.get_indices: List.chop")
  }
  let indices = ctx.firstn(indb.mind_nrealdecls)
  LibBindingState::weaken_context(
    @engine.Vars::subst_instance_context(u, @engine.of_rel_context(indices)),
  )
}

///|
/// [make_case_or_projections naming_vars mib ind indb u key_uparams
/// key_nuparams params indices mk_case_pred case_relevance tm_match tc]:
/// creates a new match.
pub fn LibBinding::make_case_or_projections(
  naming_vars : NamingScheme,
  mib : @kernel.MutualInductiveBody,
  ind : @kernel.Inductive,
  indb : @kernel.OneInductiveBody,
  u : @kernel.Instance,
  key_uparams : @list.List[AccessKey],
  key_nuparams : @list.List[AccessKey],
  params : Array[@kernel.Constr],
  indices : Array[@kernel.Constr],
  mk_case_pred : (@list.List[AccessKey], AccessKey) -> LibBindingT[
    @kernel.Constr,
  ],
  case_relevance : @kernel.Relevance,
  tm_match : @kernel.Constr,
  tc : (
    (@list.List[AccessKey], @list.List[AccessKey], @list.List[AccessKey], Int32),
  ) -> LibBindingT[@kernel.Constr],
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => {
    let env = s.env
    let case_info = make_case_info(env, ind, MatchStyle)
    let case_invert : @kernel.CaseInvert = if internal_should_invert_case(
        env,
        sigma,
        @engine.ERelevance::kind(sigma, case_relevance),
        case_info,
      ) {
      CaseInvert(indices)
    } else {
      NoInvert
    }
    let case_pred : LibBindingT[@kernel.CaseReturn] = (s, sigma) => {
      // indices
      let (sigma, indices) = LibBinding::get_indices(indb, u)(s, sigma)
      LibBinding::add_context_sep(Fresh, naming_vars, indices, keys => {
        (s, sigma) => {
          let (key_fresh_indices, _, key_both) = keys
          // new var
          let (sigma, inst_ind) = LibBindingState::get_terms(
            key_uparams.concat(key_nuparams).concat(key_fresh_indices),
          )(s, sigma)
          let ty_var = @engine.mk_app_e(@engine.mk_ind_u(ind, u), inst_ind)
          let name_var_match = @kernel.BinderAnnot::make(
            Anonymous,
            relevance_of_inductive(s.env, (ind, u)),
          )
          LibBinding::add_decl(
            Fresh,
            naming_vars,
            LocalAssum(name_var_match, ty_var),
            key_var_match => {
              (s, sigma) => {
                // return type
                let (sigma, fresh_annot) = LibBindingState::get_anames(
                  key_both.concat(@list.List([key_var_match])),
                )(s, sigma)
                let (sigma, return_type) = mk_case_pred(
                  key_fresh_indices, key_var_match,
                )(s, sigma)
                (
                  sigma,
                  (
                    {
                      names: fresh_annot,
                      body: return_type,
                      relevance: case_relevance,
                    } : @kernel.CaseReturn),
                )
              }
            },
          )(s, sigma)
        }
      })(s, sigma)
    }
    let branch = (pos_ctor : Int32, ctor : (@kernel.RelContext, @kernel.Constr)) => {
      (s : LibBindingState, sigma : @engine.EvarMap) => {
        let (sigma, args) = LibBinding::get_args(mib, u, ctor)(s, sigma)
        let args = args.0
        LibBinding::add_context_sep(Old, naming_vars, args, keys => {
          (s, sigma) => {
            let (key_args, key_letin, key_both) = keys
            let (sigma, branches_body) = tc(
              (key_args, key_letin, key_both, pos_ctor),
            )(s, sigma)
            let (sigma, names_args) = LibBindingState::get_anames(key_both)(
              s, sigma,
            )
            (
              sigma,
              ({ names: names_args, body: branches_body, } : @kernel.CaseBranch),
            )
          }
        })(s, sigma)
      }
    }
    let (sigma, case_pred) = case_pred(s, sigma)
    let (sigma, branches) = LibBindingState::array_mapi(branch, indb.mind_nf_lc)(
      s, sigma,
    )
    let env = s.env
    let e = @kernel.expand_case(
      env, case_info, u, params, case_pred, case_invert, tm_match, branches,
    )
    let c = simple_make_case_or_project(
      env,
      sigma,
      e.ci,
      (e.ret, e.ret_relevance),
      e.invert,
      e.scrutinee,
      e.branches,
    )
    (sigma, c)
  }
}
