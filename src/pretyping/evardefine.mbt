// Port of pretyping/evardefine.ml: refining evars to products, lambdas,
// sorts, inductive types and arrays; type/value constraints.
//
// Deviations:
// * [EConstr.destSort] / [destProd] / [destEvar] / [destLambda] raising
//   [DestKO] propagate it (the functions are [raise]), as the uncaught OCaml
//   exception would.
// * [assert false] is [abort].
// * The OCaml optional argument [?name:Id.t] is [name? : String].
// * Lists ([evar_absorb_arguments]) are [@list.List]s.
// * [Filter.extend] is [@engine.Filter::extend_left] ([extend] is a MoonBit
//   keyword); [Environ.QConstant.equal] is the structural equality of
//   constant names (no user/canonical pair, see PORTING.md).

///|
/// [env_nf_evar sigma env]
pub fn env_nf_evar(sigma : @engine.EvarMap, env : @kernel.Env) -> @kernel.Env {
  @engine.process_rel_context(
    (d, e) => e.push_rel(d.map(c => @engine.nf_evar(sigma, c))),
    env,
  )
}

///|
/// [env_nf_betaiotaevar sigma env]
pub fn env_nf_betaiotaevar(
  sigma : @engine.EvarMap,
  env : @kernel.Env,
) -> @kernel.Env {
  @engine.process_rel_context(
    (d, env) => env.push_rel(d.map(c => nf_betaiota(env, sigma, c))),
    env,
  )
}

// Operations on value/type constraints ----------------------------------------

///|
/// [type_constraint]
pub type TypeConstraint = @kernel.Constr?

///|
/// [val_constraint]
pub type ValConstraint = @kernel.Constr?

///|
/// [empty_tycon]: the empty type constraint.
pub let empty_tycon : TypeConstraint = None

///|
/// [mk_tycon ty]: builds a type constraint.
pub fn mk_tycon(ty : @kernel.Constr) -> TypeConstraint {
  Some(ty)
}

///|
/// [empty_valcon]: constrains the value of a type.
pub let empty_valcon : ValConstraint = None

///|
/// [mk_valcon c]: builds a value constraint.
pub fn mk_valcon(c : @kernel.Constr) -> ValConstraint {
  Some(c)
}

// Refining an evar to a product -----------------------------------------------

///|
/// [define_pure_evar_as_product env evd na evk]
fn evardefine_define_pure_evar_as_product(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  na : String?,
  evk : Int,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let evi = evd.find_undefined(evk)
  let evenv = @engine.evar_env(env, evi)
  let id = match na {
    Some(id) => id
    None => @engine.default_dependent_ident
  }
  let id = @engine.next_ident_away(id, @engine.evar_hyps(evi).ids())
  let concl = whd_all(evenv, evd, @engine.evar_concl(evi))
  let s = @engine.dest_sort(evd, concl)
  let evksrc = @engine.evar_source(evi)
  let src = @engine.subterm_source(evk, where_=Domain, evksrc)
  let (evd1, (dom, u1)) = @engine.new_type_evar(
    evenv,
    evd,
    @engine.univ_flexible_alg,
    src~,
    filter=@engine.evar_filter(evi),
  )
  let rdom = @engine.ESorts::relevance_of_sort(u1)
  let (evd2, rng) = {
    let newenv = @engine.push_named(ProofVar, NLocalAssum(id, rdom, dom), evenv)
    let src = @engine.subterm_source(evk, where_=Codomain, evksrc)
    let filter = @engine.Filter::extend_left(1, @engine.evar_filter(evi))
    if env.is_impredicative_sort(@engine.ESorts::kind(evd1, s)) {
      // Impredicative product, conclusion must fall in [Prop].
      @engine.new_evar(newenv, evd1, concl, src~, filter~)
    } else {
      let status = @engine.univ_flexible_alg
      let (evd3, (rng, srng)) = @engine.new_type_evar(
        newenv,
        evd1,
        status,
        src~,
        filter~,
      )
      let prods = @kernel.sort_of_product(
        env,
        @engine.ESorts::kind(evd3, u1),
        @engine.ESorts::kind(evd3, srng),
      )
      let evd3 = evd3.set_leq_sort(@engine.ESorts::make(prods), s)
      (evd3, rng)
    }
  }
  let prod = @engine.mk_prod(
    @kernel.BinderAnnot::make(Name(id), rdom),
    dom,
    @engine.Vars::subst_var(evd2, id, rng),
  )
  let evd3 = evd2.define(evk, prod)
  (evd3, prod)
}

///|
/// [define_evar_as_product env evd ?name (evk, args)]: refine an applied evar
/// to a product and return its instantiation.
pub fn define_evar_as_product(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  name? : String,
  ev : (Int, @clib.SList[@kernel.Constr]),
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (evk, args) = ev
  let (evd, prod) = evardefine_define_pure_evar_as_product(env, evd, name, evk)
  // Quick way to compute the instantiation of evk with args
  let (na, dom, rng) = @engine.dest_prod(evd, prod)
  let evdom = @engine.mk_evar((@engine.dest_evar(evd, dom).0, args))
  let evrngargs = @clib.SList::cons(
    @engine.mk_rel(1),
    args.skip_map(c => @engine.Vars::lift(1, c)),
  )
  let evrng = @engine.mk_evar((@engine.dest_evar(evd, rng).0, evrngargs))
  (evd, @engine.mk_prod(na, evdom, evrng))
}

// Refine an evar with an abstraction
//
// I.e., solve x1..xq |- ?e:T(x1..xq) with e:=λy:A.?e'[x1..xq,y] where:
// - either T(x1..xq) = πy:A(x1..xq).B(x1..xq,y)
//   or T(x1..xq) = ?d[x1..xq] and we define ?d := πy:?A.?B
//      with x1..xq |- ?A:Type and x1..xq,y |- ?B:Type
// - x1..xq,y:A |- ?e':B

///|
/// [define_pure_evar_as_lambda env evd name evk]
fn evardefine_define_pure_evar_as_lambda(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  name : String?,
  evk : Int,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let evi = evd.find_undefined(evk)
  let evenv = @engine.evar_env(env, evi)
  let typ = whd_all(evenv, evd, @engine.evar_concl(evi))
  let (evd1, (na, dom, rng)) = match @engine.kind(evd, typ) {
    Prod(na, dom, rng) => (evd, (na, dom, rng))
    Evar(e, a) => {
      let (evd, typ) = define_evar_as_product(env, evd, name?, (e, a))
      (evd, @engine.dest_prod(evd, typ))
    }
    _ => error_not_product(env, evd, typ)
  }
  let avoid = @engine.evar_hyps(evi).ids()
  let id_name = @engine.next_name_away_with_default_using_types(
    evenv,
    evd,
    "x",
    na.name,
    avoid,
    whd_evar(evd, dom),
  )
  let id_r = na.relevance
  let newenv = @engine.push_named(
    ProofVar,
    NLocalAssum(id_name, id_r, dom),
    evenv,
  )
  let filter = @engine.Filter::extend_left(1, @engine.evar_filter(evi))
  let src = @engine.subterm_source(evk, where_=Body, @engine.evar_source(evi))
  let abstract_arguments = @engine.abstraction_abstract_last(
    @engine.evar_abstract_arguments(evi),
  )
  let evty = @engine.Vars::subst1(@engine.mk_var(id_name), rng)
  let typeclass_candidate = is_maybe_class_type(newenv, evd1, evty)
  let (evd2, body) = @engine.new_evar(
    typeclass_candidate~,
    newenv,
    evd1,
    src~,
    evty,
    filter~,
    abstract_arguments~,
  )
  let lam = @engine.mk_lambda(
    @kernel.BinderAnnot::make(Name(id_name), id_r),
    dom,
    @engine.Vars::subst_var(evd2, id_name, body),
  )
  (evd2.define(evk, lam), lam)
}

///|
/// [define_evar_as_lambda env evd ?name (evk, args)]
pub fn define_evar_as_lambda(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  name? : String,
  ev : (Int, @clib.SList[@kernel.Constr]),
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (evk, args) = ev
  let (evd, lam) = evardefine_define_pure_evar_as_lambda(env, evd, name, evk)
  // Quick way to compute the instantiation of evk with args
  let (na, dom, body) = @engine.dest_lambda(evd, lam)
  let evbodyargs = @clib.SList::cons(
    @engine.mk_rel(1),
    args.skip_map(c => @engine.Vars::lift(1, c)),
  )
  let evbody = @engine.mk_evar((@engine.dest_evar(evd, body).0, evbodyargs))
  (evd, @engine.mk_lambda(na, dom, evbody))
}

///|
/// [evar_absorb_arguments env evd (evk, args) l]: instantiate an evar by as
/// many lambda's as needed so that its arguments are moved to the evar
/// substitution (i.e. turn [?x[vars1:=args1] args] into
/// [?y[vars1:=args1,vars:=args]] with
/// [vars1 |- ?x:=\vars.?y[vars1:=vars1,vars:=vars]]).
pub fn evar_absorb_arguments(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  ev : (Int, @clib.SList[@kernel.Constr]),
  l : @list.List[@kernel.Constr],
) -> (@engine.EvarMap, (Int, @clib.SList[@kernel.Constr])) raise {
  match l {
    Empty => (evd, ev)
    More(a, tail=l) => {
      let (evk, args) = ev
      // TODO: optimize and avoid introducing intermediate evars
      let (evd, lam) = evardefine_define_pure_evar_as_lambda(
        env,
        evd,
        None,
        evk,
      )
      let (_, _, body) = @engine.dest_lambda(evd, lam)
      let evk = @engine.dest_evar(evd, body).0
      evar_absorb_arguments(env, evd, (evk, @clib.SList::cons(a, args)), l)
    }
  }
}

// Refining an evar to a sort ----------------------------------------------------

///|
/// [define_evar_as_sort env evd (ev, args)]
pub fn define_evar_as_sort(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  ev : (Int, @clib.SList[@kernel.Constr]),
) -> (@engine.EvarMap, @kernel.Sort) raise {
  let (ev, _) = ev
  let (evd, s) = evd.new_sort_variable(@engine.univ_flexible)
  let evi = evd.find_undefined(ev)
  let concl = whd_all(
    @engine.evar_env(env, evi),
    evd,
    @engine.evar_concl(evi),
  )
  let sort = @engine.dest_sort(evd, concl)
  let evd_ = evd.define(ev, @engine.mk_sort(s))
  (evd_.set_leq_sort(@engine.ESorts::super_(evd_, s), sort), s)
}

// Refining an evar to an inductive type applied to evars -------------------------

///|
/// [define_pure_evar_as_inductive env evd evk ind]
fn evardefine_define_pure_evar_as_inductive(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  evk : Int,
  ind : @kernel.Inductive,
) -> (
  @engine.EvarMap,
  (@kernel.Inductive, @kernel.Instance),
  Array[@kernel.Constr],
) raise {
  let evi = evd.find_undefined(evk)
  let evenv = @engine.evar_env(env, evi)
  let concl = whd_all(evenv, evd, @engine.evar_concl(evi))
  let s = @engine.dest_sort(evd, concl)
  let src = @engine.subterm_source(evk, @engine.evar_source(evi))
  let filter = @engine.evar_filter(evi)
  let (evd, indu) = evd.fresh_inductive_instance(evenv, ind)
  let arity = e_type_of_inductive(evenv, evd, indu.0, indu.1)
  // [instantiate evd [] arity]
  let mut evd = evd
  let args : Array[@kernel.Constr] = []
  let mut ty = arity
  let mut s_opt : @kernel.Sort? = None
  while s_opt is None {
    match @engine.kind(evd, whd_all(evenv, evd, ty)) {
      Prod(_, dom, rng) => {
        let (evd1, arg) = @engine.new_evar(
          evenv,
          evd,
          src~,
          filter~,
          typeclass_candidate=false,
          dom,
        )
        evd = evd1
        args.push(arg)
        ty = @engine.Vars::subst1(arg, rng)
      }
      Sort(s_) => s_opt = Some(s_)
      _ => abort("Assert_failure: Evardefine.define_pure_evar_as_inductive")
    }
  }
  let s_ = s_opt.unwrap()
  let evd = evd.set_leq_sort(s_, s)
  let ty = @engine.mk_app_e(@engine.mk_ind_u(indu.0, indu.1), args)
  (evd.define(evk, ty), indu, args)
}

///|
/// [define_evar_as_inductive env sigma ev ind]: refines [ev], the type of a
/// term, to the inductive type [ind] applied to fresh evars, and returns that
/// type.
pub fn define_evar_as_inductive(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  ev : (Int, @clib.SList[@kernel.Constr]),
  ind : @kernel.Inductive,
) -> (
  @engine.EvarMap,
  (@kernel.Inductive, @kernel.Instance),
  Array[@kernel.Constr],
) raise {
  let (evk, args) = ev
  let (evd, hd, indargs) = evardefine_define_pure_evar_as_inductive(
    env,
    evd,
    evk,
    ind,
  )
  // Quick way to compute the instantiation of evk with args
  let res = []
  for c in indargs {
    res.push(@engine.mk_evar((@engine.dest_evar(evd, c).0, args)))
  }
  (evd, hd, res)
}

// Unify with unknown array --------------------------------------------------------

///|
/// [presplit env sigma c]: used for bidi heuristic when typing lambdas.
/// Transforms an applied evar to an evar with bigger context (ie [?X e] to
/// [?X'@{y=e}]).
pub fn presplit(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let c = whd_all(env, sigma, c)
  match @engine.kind(sigma, c) {
    App(h, args) if @engine.is_evar(sigma, h) => {
      let (sigma, lam) = define_evar_as_lambda(
        env,
        sigma,
        @engine.dest_evar(sigma, h),
      )
      // XXX could be just whd_all -> no recursion?
      presplit(env, sigma, @engine.mk_app_e(lam, args))
    }
    _ => (sigma, c)
  }
}

///|
/// [define_pure_evar_as_array env sigma evk]
fn evardefine_define_pure_evar_as_array(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  evk : Int,
) -> @engine.EvarMap raise {
  let evi = sigma.find_undefined(evk)
  let evenv = @engine.evar_env(env, evi)
  let evksrc = @engine.evar_source(evi)
  let src = @engine.subterm_source(evk, where_=Domain, evksrc)
  let (sigma, u) = sigma.new_univ_level_variable(@engine.univ_flexible)
  let s_ = @engine.ESorts::make(
    @kernel.Sort::of_univ(@kernel.Universe::make(u)),
  )
  let (sigma, ty) = @engine.new_evar(
    evenv,
    sigma,
    typeclass_candidate=false,
    src~,
    filter=@engine.evar_filter(evi),
    @engine.mk_sort(s_),
  )
  let concl = whd_all(evenv, sigma, @engine.evar_concl(evi))
  let s = @engine.dest_sort(sigma, concl)
  // array@{u} ty : Type@{u} <= Type@{s}
  let sigma = sigma.set_leq_sort(s_, s)
  let ar = @kernel.type_of_array(env, { quals: [], univs: [u] })
  sigma.define(evk, @engine.mk_app_e(ar, [ty]))
}

///|
/// [is_array_const env sigma c]
fn evardefine_is_array_const(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, c) {
    Const(cst, _) =>
      match env.retroknowledge.retro_array {
        None => false
        Some(cst_) => cst == cst_
      }
    _ => false
  }
}

///|
/// [split_as_array env sigma tycon]: if the constraint can be made to look
/// like [array A] return [A], otherwise return [None] (this makes later
/// coercion possible).
pub fn split_as_array(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  tycon : TypeConstraint,
) -> (@engine.EvarMap, TypeConstraint) raise {
  match tycon {
    None => (sigma0, None)
    Some(c) => {
      let (sigma, c) = presplit(env, sigma0, c)
      match @engine.kind(sigma, c) {
        App(h, [ty]) if evardefine_is_array_const(env, sigma, h) =>
          (sigma, Some(ty))
        Evar(ev, _) => {
          let sigma = evardefine_define_pure_evar_as_array(env, sigma, ev)
          let ty = match @engine.kind(sigma, c) {
            App(_, [ty]) => ty
            _ => abort("Assert_failure: Evardefine.split_as_array")
          }
          (sigma, Some(ty))
        }
        _ => (sigma0, None)
      }
    }
  }
}

///|
/// [valcon_of_tycon x]
pub fn valcon_of_tycon(x : TypeConstraint) -> ValConstraint {
  x
}

///|
/// [lift_tycon n]
pub fn lift_tycon(n : Int, tycon : TypeConstraint) -> TypeConstraint {
  tycon.map(c => @engine.Vars::lift(n, c))
}

///|
/// [pr_tycon env sigma tycon]: debug pretty-printer.
pub fn pr_tycon(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tycon : TypeConstraint,
) -> @lib.Pp {
  match tycon {
    None => @lib.str("None")
    Some(t) => @engine.Internal::print_constr_env(env, sigma, t)
  }
}
