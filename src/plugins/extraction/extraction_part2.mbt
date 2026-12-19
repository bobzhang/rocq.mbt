// Port of plugins/extraction/extraction.ml (+ extraction.mli), second
// part: the type of constants, the extraction of terms (applications,
// constants, constructors, cases, fixpoints), ML declarations
// ([extract_constant], [extract_constant_spec], [extract_with_type],
// [extract_fixpoint], [extract_constr], [extract_inductive]) and
// [logical_decl] / [logical_spec]. The deviations are listed in the header
// of extraction.mbt.

// Extraction of the type of a constant.

///|
/// [record_constant_type table env sg kn inst opt_typ]
fn record_constant_type(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  kn : @kernel.Constant,
  inst : InfvInst,
  opt_typ : @kernel.Constr?,
) -> MlSchema raise {
  let cb = env.lookup_constant(kn)
  match lookup_cst_type(table.get_table(), kn, inst, cb) {
    Some(schema) => schema
    None => {
      let typ = match opt_typ {
        None => qmono(cb.const_universes, inst, cb.const_type)
        Some(typ) => typ
      }
      let mlt = extract_type(
        table,
        env,
        sg,
        @list.List([]),
        1,
        typ,
        @list.List([]),
      )
      let schema = (type_maxvar(mlt), mlt)
      add_cst_type(table.get_table(), kn, inst, cb, schema)
      schema
    }
  }
}

// Extraction of a term.
//
// Precondition: [(c args)] is not a type scheme, and is informative.
//
// [mle] is a ML environment [Mlenv.t].
// [mlt] is the ML type we want our extraction of [(c args)] to have.

///|
/// [extract_term table env sg mle mlt c args]
fn extract_term(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  mle : Mlenv,
  mlt : MlType,
  c : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> MlAst raise {
  match @engine.kind(sg, c) {
    App(f, a) =>
      extract_term(table, env, sg, mle, mlt, f, @list.List(a).concat(args))
    Lambda(n, t, d) => {
      let id = id_of_name(n.name)
      let idna : @kernel.BinderAnnot = {
        name: Name(id),
        relevance: n.relevance,
      }
      match args {
        More(a, tail=l) => {
          // We make as many [LetIn] as possible.
          let l_ = l.map(x => @engine.Vars::lift(1, x))
          let d_ = @engine.mk_letin(idna, a, t, applistc(d, l_))
          extract_term(table, env, sg, mle, mlt, d_, @list.List([]))
        }
        Empty => {
          let env_ = push_rel_assum((idna, t), env)
          let (id, a) = match check_default(env, sg, t) {
            None => (Id(id), new_meta(()))
            Some(d) => (Dummy, Tdummy(d))
          }
          let b = new_meta(())
          // If [mlt] cannot be unified with an arrow type, then magic!
          let magic = needs_magic((mlt, Tarr(a, b)))
          let d_ = extract_term(
            table,
            env_,
            sg,
            mle.push_type(a),
            b,
            d,
            @list.List([]),
          )
          put_magic_if(magic, MLlam(id, d_))
        }
      }
    }
    LetIn(n, c1, t1, c2) => {
      let id = id_of_name(n.name)
      let env_ = @engine.push_rel(
        LocalDef({ name: Name(id), relevance: n.relevance, }, c1, t1),
        env,
      )
      // We directly push the args inside the [LetIn].
      // TODO: the opt_let_app flag is supposed to prevent that
      let args_ = args.map(x => @engine.Vars::lift(1, x))
      match check_default(env, sg, t1) {
        None => {
          let a = new_meta(())
          let c1_ = extract_term(table, env, sg, mle, a, c1, @list.List([]))
          // The type of [c1'] is generalized and stored in [mle].
          let mle_ = if generalizable(c1_) {
            mle.push_gen(a)
          } else {
            mle.push_type(a)
          }
          MLletin(
            Id(id),
            c1_,
            extract_term(table, env_, sg, mle_, mlt, c2, args_),
          )
        }
        Some(d) => {
          let mle_ = mle.push_std_type(Tdummy(d))
          ast_pop(extract_term(table, env_, sg, mle_, mlt, c2, args_))
        }
      }
    }
    Const(kn, u) => extract_cst_app(table, env, sg, mle, mlt, (kn, u), args)
    Construct(cp, u) =>
      extract_cons_app(table, env, sg, mle, mlt, (cp, u), args)
    Proj(p, _, c) => {
      let p = p.repr
      let term = fake_match_projection(env, p)
      let ind = match
        @pretyping.find_rectype(env, sg, @pretyping.get_type_of(env, sg, c)) {
        Some(ind) => ind
        None => raise @clib.NotFound
      }
      let (indf, _) = @pretyping.dest_ind_type(ind)
      let (_, indargs) = @pretyping.dest_ind_family(indf)
      extract_term(
        table,
        env,
        sg,
        mle,
        mlt,
        @pretyping.beta_applist(
          sg,
          (@engine.of_constr(term), indargs.concat(@list.List([c]))),
        ),
        args,
      )
    }
    Rel(n) => {
      // As soon as the expected [mlt] for the head is known,
      // we unify it with an fresh copy of the stored type of [Rel n].
      let extract_rel = (mlt : MlType) => put_magic((mlt, mle.get(n)), MLrel(n))
      extract_app(table, env, sg, mle, mlt, mlt => extract_rel(mlt), args)
    }
    Case(ci, u, _, _, _, _, _) => {
      // If invert_case then this is a match that will get erased later,
      // but right now we don't care.
      let ec = @engine.expand_case_e(env, sg, c)
      let c0 = ec.scrutinee
      let br = ec.branches
      let ip = ci.ind
      extract_app(
        table,
        env,
        sg,
        mle,
        mlt,
        mlt => extract_case(table, env, sg, mle, (ip, u, c0, br), mlt),
        args,
      )
    }
    Fix({ index: i, decl: recd, .. }) =>
      extract_app(
        table,
        env,
        sg,
        mle,
        mlt,
        mlt => extract_fix(table, env, sg, mle, i, recd, mlt),
        args,
      )
    CoFix({ index: i, decl: recd, }) =>
      extract_app(
        table,
        env,
        sg,
        mle,
        mlt,
        mlt => extract_fix(table, env, sg, mle, i, recd, mlt),
        args,
      )
    Cast(c, _, _) => extract_term(table, env, sg, mle, mlt, c, args)
    Evar(_) | Meta(_) => MLaxiom("evar")
    Var(v) => {
      // Only during Show Extraction
      let ty = match @engine.lookup_named(v, env) {
        Some(d) => d.get_type()
        None => raise @clib.NotFound
      }
      let vty = extract_type(
        table,
        env,
        sg,
        @list.List([]),
        0,
        ty,
        @list.List([]),
      )
      let r : Global = { glob: VarRef(v), inst: InfvInst::empty(), }
      let extract_var = (mlt : MlType) => put_magic((mlt, vty), MLglob(r))
      extract_app(table, env, sg, mle, mlt, mlt => extract_var(mlt), args)
    }
    Int(i) => {
      guard args.is_empty() else { abort("extract_term: assert failure") }
      MLuint(i)
    }
    Float(f) => {
      guard args.is_empty() else { abort("extract_term: assert failure") }
      MLfloat(f)
    }
    String(s) => {
      guard args.is_empty() else { abort("extract_term: assert failure") }
      MLstring(s)
    }
    Array(_u, t, def, _ty) => {
      guard args.is_empty() else { abort("extract_term: assert failure") }
      let a = new_meta(())
      let ml_arr = t.map(c => {
        extract_term(table, env, sg, mle, a, c, @list.List([]))
      })
      let def = extract_term(table, env, sg, mle, a, def, @list.List([]))
      MLparray(ml_arr, def)
    }
    Ind(_) | Prod(_) | Sort(_) => abort("extract_term: assert false")
  }
}

///|
/// [extract_maybe_term table env sg mle mlt c]: [extract_term] for usual
/// terms, else [MLdummy].
fn extract_maybe_term(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  mle : Mlenv,
  mlt : MlType,
  c : @kernel.Constr,
) -> MlAst raise {
  match check_default(env, sg, type_of(env, sg, c)) {
    None => extract_term(table, env, sg, mle, mlt, c, @list.List([]))
    Some(d) => put_magic((mlt, Tdummy(d)), MLdummy(d))
  }
}

///|
/// [extract_app table env sg mle mlt mk_head args]: generic way to deal
/// with an application. We first type all arguments starting with unknown
/// meta types. This gives us the expected type of the head. Then we use
/// the [mk_head] to produce the ML head from this type.
fn extract_app(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  mle : Mlenv,
  mlt : MlType,
  mk_head : (MlType) -> MlAst raise,
  args : @list.List[@kernel.Constr],
) -> MlAst raise {
  let metas = args.map(a => new_meta(a))
  let type_head = type_recomp((metas, mlt))
  let mlargs = metas
    .zip(args)
    .map(ta => extract_maybe_term(table, env, sg, mle, ta.0, ta.1))
  mlapp(mk_head(type_head), mlargs)
}

///|
/// [make_mlargs table env sg e s args typs]: auxiliary function used to
/// extract arguments of constant or constructor (the last arguments are
/// extracted first, as OCaml evaluates [x :: f rest]).
fn make_mlargs(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  e : Mlenv,
  s : Signature,
  args : @list.List[@kernel.Constr],
  typs : @list.List[MlType],
) -> @list.List[MlAst] raise {
  fn f(
    la : @list.List[@kernel.Constr],
    lt : @list.List[MlType],
    s : Signature,
  ) -> @list.List[MlAst] raise {
    match (la, lt, s) {
      (Empty, Empty, _) => @list.List([])
      (More(a, tail=la), More(t, tail=lt), Empty) => {
        let rest = f(la, lt, @list.List([]))
        rest.prepend(extract_maybe_term(table, env, sg, e, t, a))
      }
      (More(a, tail=la), More(t, tail=lt), More(Keep, tail=s)) => {
        let rest = f(la, lt, s)
        rest.prepend(extract_maybe_term(table, env, sg, e, t, a))
      }
      (More(_, tail=la), More(_, tail=lt), More(_, tail=s)) => f(la, lt, s)
      _ => abort("make_mlargs: assert false")
    }
  }

  f(args, typs, s)
}

///|
/// [extract_cst_app table env sg mle mlt (kn, u) args]: extraction of a
/// constant applied to arguments.
fn extract_cst_app(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  mle : Mlenv,
  mlt : MlType,
  knu : (@kernel.Constant, @kernel.Instance),
  args : @list.List[@kernel.Constr],
) -> MlAst raise {
  let (kn, u) = knu
  let inst = InfvInst::ground(@engine.EInstance::kind(sg, u))
  // First, the [ml_schema] of the constant, in expanded version.
  let (nb, t) = record_constant_type(table, env, sg, kn, inst, None)
  let schema = (nb, extr_expand(table, env, t))
  // Can we instantiate types variables for this constant ?
  // In Ocaml, inside the definition of this constant, the answer is no.
  let instantiated = if lang() == Ocaml &&
    current_fixpoints.val.any(c => kn.user_equal(c)) {
    var2var_prime(schema.1)
  } else {
    instantiation(schema)
  }
  // Then the expected type of this constant.
  let a = new_meta(())
  // We compare stored and expected types in two steps.
  // First, can [kn] be applied to all args ?
  let metas = args.map(a => new_meta(a))
  let magic1 = needs_magic((type_recomp((metas, a)), instantiated))
  // Second, is the resulting type compatible with the expected type [mlt] ?
  let magic2 = needs_magic((a, mlt))
  // The internal head receives a magic if [magic1]
  let r : Global = { glob: ConstRef(kn), inst, }
  let head = put_magic_if(magic1, MLglob(r))
  // Now, the extraction of the arguments.
  let s_full = type2signature(table, env, schema.1)
  let s_full = sign_with_implicits(r, s_full, 0)
  let s = sign_no_final_keeps(s_full)
  let ls = s.length()
  let la = args.length()
  // The ml arguments, already expunged from known logical ones
  let mla = make_mlargs(table, env, sg, mle, s, args, metas)
  // For strict languages, purely logical signatures lead to a dummy lam
  // (except when [Kill Ktype] everywhere). So a [MLdummy] is left
  // accordingly.
  let optdummy = match sign_kind(s_full) {
    UnsafeLogicalSig if lang() != Haskell => @list.List([MLdummy(Kprop)])
    _ => @list.List([])
  }
  // Different situations depending of the number of arguments:
  if la >= ls {
    // Enough args, cleanup already done in [mla], we only add the
    // additional dummy if needed.
    put_magic_if(magic2 && !magic1, mlapp(head, optdummy.concat(mla)))
  } else {
    // Partially applied function with some logical arg missing.
    // We complete via eta and expunge logical args.
    let ls_ = ls - la
    let s_ = extr_skipn(la, s)
    let mla = mla.map(x => ast_lift(ls_, x)).concat(eta_args_sign(ls_, s_))
    let e = anonym_or_dummy_lams(mlapp(head, mla), s_)
    put_magic_if(magic2, remove_n_lams(optdummy.length(), e))
  }
}

///|
/// [extract_cons_app table env sg mle mlt (cp, u) args]: extraction of an
/// inductive constructor applied to arguments.
/// - In ML, constructor arguments are uncurryfied.
/// - We managed to suppress logical parts inside inductive definitions,
///   but they must appears outside (for partial applications for
///   instance)
/// - We also suppressed all Rocq parameters to the inductives, since they
///   are fixed, and thus are not used for the computation.
fn extract_cons_app(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  mle : Mlenv,
  mlt : MlType,
  cpu : (@kernel.Constructor, @kernel.Instance),
  args : @list.List[@kernel.Constr],
) -> MlAst raise {
  let (cp, u) = cpu
  let ip = cp.ind
  let kn = ip.mind
  let i = ip.idx
  let j = cp.idx
  // First, we build the type of the constructor, stored in small pieces.
  let inst = InfvInst::ground(@engine.EInstance::kind(sg, u))
  let mi = extract_ind(table, env, kn, inst)
  let params_nb = mi.ind_nparams
  let oi = mi.ind_packets[i]
  let nb_tvars = oi.ip_vars.length()
  let types = oi.ip_types[j - 1].map(t => extr_expand(table, env, t))
  let list_tvar = extr_interval(1, nb_tvars).map(i => Tvar(i))
  let gind : Global = { glob: IndRef(ip), inst, }
  let gcstr : Global = { glob: ConstructRef(cp), inst, }
  let type_cons = type_recomp((types, Tglob(gind, list_tvar)))
  let type_cons = instantiation((nb_tvars, type_cons))
  // Then, the usual variables [s], [ls], [la], ...
  let s = types.map(t => type2sign(table, env, t))
  let s = sign_with_implicits(gcstr, s, params_nb)
  let ls = s.length()
  let la = args.length()
  guard la <= ls + params_nb else { abort("extract_cons_app: assert failure") }
  let la_ = if la - params_nb > 0 { la - params_nb } else { 0 }
  let args_ = extr_lastn(la_, args)
  // Now, we build the expected type of the constructor
  let metas = args_.map(a => new_meta(a))
  // If stored and expected types differ, then magic!
  let a = new_meta(())
  let magic1 = needs_magic((type_cons, type_recomp((metas, a))))
  let magic2 = needs_magic((a, mlt))
  let head = (mla : @list.List[MlAst]) => {
    if mi.ind_kind is Singleton {
      put_magic_if(magic1, extr_hd(mla)) // assert (List.length mla = 1)
    } else {
      let typeargs = match type_decomp(type_cons).1 {
        Tglob(_, l) => l.map(type_simpl)
        _ => abort("extract_cons_app: assert false")
      }
      let typ = Tglob(gind, typeargs)
      put_magic_if(magic1, MLcons(typ, gcstr, mla))
    }
  }
  // Different situations depending of the number of arguments:
  if la < params_nb {
    let head_ = head(eta_args_sign(ls, s))
    put_magic_if(
      magic2,
      dummy_lams(anonym_or_dummy_lams(head_, s), params_nb - la),
    )
  } else {
    let mla = make_mlargs(table, env, sg, mle, s, args_, metas)
    if la == ls + params_nb {
      put_magic_if(magic2 && !magic1, head(mla))
    } else {
      // [ params_nb <= la <= ls + params_nb ]
      let ls_ = params_nb + ls - la
      let s_ = extr_lastn(ls_, s)
      let mla = mla.map(x => ast_lift(ls_, x)).concat(eta_args_sign(ls_, s_))
      put_magic_if(magic2, anonym_or_dummy_lams(head(mla), s_))
    }
  }
}

// Extraction of a case.

///|
/// [extract_case table env sg mle (ip, u, c, br) mlt]: [br] are the bodies
/// of each branch (in functional form), [ni] the number of arguments
/// without parameters in each branch.
fn extract_case(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  mle : Mlenv,
  case_ : (
    @kernel.Inductive,
    @kernel.Instance,
    @kernel.Constr,
    Array[@kernel.Constr],
  ),
  mlt : MlType,
) -> MlAst raise {
  let (ip, u, c, br) = case_
  let kn = ip.mind
  let i = ip.idx
  let ni = @pretyping.constructors_nrealargs(env, ip)
  let br_size = br.length()
  let inst = InfvInst::ground(@engine.EInstance::kind(sg, u))
  let gind : Global = { glob: IndRef(ip), inst, }
  guard ni.length() == br_size else { abort("extract_case: assert failure") }
  if br_size == 0 {
    add_recursors(table.get_table(), env, kn) // May have passed unseen if logical ...
    MLexn("absurd case")
  } else {
    // [c] has an inductive type, and is not a type scheme type.
    let t = type_of(env, sg, c)
    // The only non-informative case: [c] is of sort [Prop]/[SProp]
    if info_of_quality(sort_of(env, sg, t)) is Logic {
      add_recursors(table.get_table(), env, kn) // May have passed unseen if logical ...
      // Logical singleton case:
      // [match c with C i j k -> t] becomes [t']
      guard br_size == 1 else { abort("extract_case: assert failure") }
      let s = extr_iterate(
        (l : Signature) => l.prepend(Kill(Kprop)),
        ni[0],
        @list.List([]),
      )
      let mlt = extr_iterate(t => Tarr(Tdummy(Kprop), t), ni[0], mlt)
      let e = extract_maybe_term(table, env, sg, mle, mlt, br[0])
      case_expunge(s, e).1
    } else {
      let mi = extract_ind(table, env, kn, inst)
      let oi = mi.ind_packets[i]
      let metas = Array::makei(oi.ip_vars.length(), i => new_meta(i))
      // The extraction of the head.
      let type_head = Tglob(gind, @list.List(metas))
      let a = extract_term(table, env, sg, mle, type_head, c, @list.List([]))
      // The extraction of each branch.
      let extract_branch = (i : Int32) => {
        let r : Global = { glob: ConstructRef({ ind: ip, idx: i + 1, }), inst, }
        // The types of the arguments of the corresponding constructor.
        let f = (t : MlType) => {
          type_subst_vect(metas, extr_expand(table, env, t))
        }
        let l = oi.ip_types[i].map(f)
        // the corresponding signature
        let s = oi.ip_types[i].map(t => type2sign(table, env, t))
        let s = sign_with_implicits(r, s, mi.ind_nparams)
        // Extraction of the branch (in functional form).
        let e = extract_maybe_term(
          table,
          env,
          sg,
          mle,
          type_recomp((l, mlt)),
          br[i],
        )
        // We suppress dummy arguments according to signature.
        let (ids, e) = case_expunge(s, e)
        ((ids.rev(), Pusual(r), e) : MlBranch)
      }
      if mi.ind_kind is Singleton {
        // Informative singleton case:
        // [match c with C i -> t] becomes [let i = c' in t']
        guard br_size == 1 else { abort("extract_case: assert failure") }
        let (ids, _, e_) = extract_branch(0)
        guard ids.length() == 1 else { abort("extract_case: assert failure") }
        MLletin(tmp_id(extr_hd(ids)), a, e_)
      } else {
        // Standard case: we apply [extract_branch].
        let typs = @list.List(metas).map(type_simpl)
        let typ = Tglob(gind, typs)
        MLcase(typ, a, Array::makei(br_size, i => extract_branch(i)))
      }
    }
  }
}

///|
/// [extract_fix table env sg mle i (fi, ti, ci) mlt]: extraction of a
/// (co)-fixpoint.
fn extract_fix(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  mle : Mlenv,
  i : Int32,
  recd : @kernel.RecDecl,
  mlt : MlType,
) -> MlAst raise {
  let env = push_rec_types(recd, env)
  let metas = recd.names.map(x => new_meta(x))
  metas[i] = mlt
  let mle = metas.fold(init=mle, (mle, t) => mle.push_type(t))
  let ei = Array::makei(metas.length(), k => {
    extract_maybe_term(table, env, sg, mle, metas[k], recd.bodies[k])
  })
  MLfix(i, recd.names.map(x => id_of_name(x.name)), ei)
}

// ML declarations.

///|
/// [decomp_lams_eta_n n m env sg c t]: finds the number [n] of products in
/// the type [t], and decompose the term [c] in [n] lambdas, with
/// eta-expansion if needed.
fn decomp_lams_eta_n(
  n : Int32,
  m : Int32,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  c : @kernel.Constr,
  t : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) raise {
  let rels = @pretyping.whd_decompose_prod_n(env, sg, n, t).0
  let (rels_, c) = @engine.decompose_lambda_e(sg, c)
  let d = n - m
  // we'd better keep rels' as long as possible.
  let rels = extr_firstn(d, rels).concat(rels_)
  let eta_args = extr_interval(1, d).rev_map(i => @engine.mk_rel(i))
  (rels, applistc(@engine.Vars::lift(d, c), eta_args))
}

///|
/// [gentypvar_ok sg c]: let's try to identify some situation where
/// extracted code will allow generalisation of type variables.
fn gentypvar_ok(sg : @engine.EvarMap, c : @kernel.Constr) -> Bool {
  match @engine.kind(sg, c) {
    Lambda(_) | Const(_) => true
    App(c, v) =>
      // if all arguments are variables, these variables will
      // disappear after extraction (see [empty_s] below)
      v.all(x => @engine.is_rel(sg, x)) && gentypvar_ok(sg, c)
    Cast(c, _, _) => gentypvar_ok(sg, c)
    _ => false
  }
}

///|
/// [extract_std_constant table env sg kn inst body typ]: from a constant
/// to a ML declaration (expects [body] and [typ] to be already substituted
/// w.r.t. [inst]).
fn extract_std_constant(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  kn : @kernel.Constant,
  inst : InfvInst,
  body : @kernel.Constr,
  typ : @kernel.Constr,
) -> (MlAst, MlType) raise {
  reset_meta_count()
  // The short type [t] (i.e. possibly with abbreviations).
  let t = record_constant_type(table, env, sg, kn, inst, Some(typ)).1
  // The real type [t']: without head products, expanded,
  // and with [Tvar] translated to [Tvar'] (not instantiable).
  let (l, t_) = type_decomp(extr_expand(table, env, var2var_prime(t)))
  let s = l.map(t => type2sign(table, env, t))
  // Check for user-declared implicit information
  let s = sign_with_implicits({ glob: ConstRef(kn), inst, }, s, 0)
  // Decomposing the top level lambdas of [body].
  // If there isn't enough, it's ok, as long as remaining args
  // aren't to be pruned (and initial lambdas aren't to be all
  // removed if the target language is strict). In other situations,
  // eta-expansions create artificially enough lams (but that may
  // break user's clever let-ins and partial applications).
  let (rels, c) = {
    let n = s.length()
    let m = nb_lam(sg, body)
    if n <= m {
      decompose_lambda_n(sg, n, body)
    } else {
      let (s, s_) = extr_chop(m, s)
      if s_.all(x => x is Keep) &&
        (lang() == Haskell || !(sign_kind(s) is UnsafeLogicalSig)) {
        decompose_lambda_n(sg, m, body)
      } else {
        decomp_lams_eta_n(n, m, env, sg, body, typ)
      }
    }
  }
  // Should we do one eta-expansion to avoid non-generalizable '_a ?
  let (rels, c) = {
    let n = rels.length()
    let (s, s_) = extr_chop(n, s)
    let k = sign_kind(s)
    let empty_s = k is EmptySig || k is SafeLogicalSig
    if lang() == Ocaml &&
      empty_s &&
      !gentypvar_ok(sg, c) &&
      !s_.is_empty() &&
      type_maxvar(t) != 0 {
      decomp_lams_eta_n(n + 1, n, env, sg, body, typ)
    } else {
      (rels, c)
    }
  }
  let n = rels.length()
  let s = extr_firstn(n, s)
  let (l, l_) = extr_chop(n, l)
  let t_ = type_recomp((l_, t_))
  // The initial ML environment.
  let mle = l.fold(init=Mlenv::empty(), (mle, t) => mle.push_std_type(t))
  // The lambdas names.
  let ids = rels.map(nt => Id(id_of_name(nt.0.name)))
  // The according Rocq environment.
  let env = push_rels_assum(rels, env)
  // The real extraction:
  let e = extract_term(table, env, sg, mle, t_, c, @list.List([]))
  // Expunging term and type from dummy lambdas.
  let trm = term_expunge(s, (ids, e))
  (trm, extraction_type_expunge_from_sign(table, env, s, t))
}

///|
/// [extract_axiom table env sg kn inst typ]: extracts the type of an
/// axiom, honors the Extraction Implicit declaration.
fn extract_axiom(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  kn : @kernel.Constant,
  inst : InfvInst,
  typ : @kernel.Constr,
) -> MlType raise {
  reset_meta_count()
  // The short type [t] (i.e. possibly with abbreviations).
  let t = record_constant_type(table, env, sg, kn, inst, Some(typ)).1
  // The real type [t']: without head products, expanded,
  // and with [Tvar] translated to [Tvar'] (not instantiable).
  let (l, _) = type_decomp(extr_expand(table, env, var2var_prime(t)))
  let s = l.map(t => type2sign(table, env, t))
  // Check for user-declared implicit information
  let s = sign_with_implicits({ glob: ConstRef(kn), inst, }, s, 0)
  extraction_type_expunge_from_sign(table, env, s, t)
}

///|
/// [extract_fixpoint table env sg vkn inst (fi, ti, ci)]
pub fn extract_fixpoint(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  vkn : Array[@kernel.Constant],
  inst : InfvInst,
  recd : @kernel.RecDecl,
) -> MlDecl raise {
  let ti = recd.types
  let ci = recd.bodies
  let n = vkn.length()
  let types = Array::make(n, Tdummy(Kprop))
  let terms = Array::make(n, MLdummy(Kprop))
  let kns = @list.List(vkn)
  current_fixpoints.val = kns
  // for replacing recursive calls [Rel ..] by the corresponding [Const]:
  let mut sg = sg
  let sub : Array[@kernel.Constr] = []
  for con in kns.rev() {
    let (sg_, c) = @engine.fresh_global_e(env, sg, ConstRef(con))
    sg = sg_
    sub.push(c)
  }
  for i in 0..<n {
    if !(info_of_quality(sort_of(env, sg, ti[i])) is Logic) {
      let (e, t) = extr_singleton_handler(() => {
        extract_std_constant(
          table,
          env,
          sg,
          vkn[i],
          inst,
          @engine.Vars::substl(sub, ci[i]),
          ti[i],
        )
      })
      terms[i] = e
      types[i] = t
    }
  }
  current_fixpoints.val = @list.List([])
  Dfix(vkn.map(kn => { glob: ConstRef(kn), inst, }), terms, types)
}

///|
/// [extract_constant table access env kn inst cb]
pub fn extract_constant(
  table : State,
  access : @library.IndirectAccessor,
  env : @kernel.Env,
  kn : @kernel.Constant,
  inst : InfvInst,
  cb : @kernel.ConstantBody,
) -> MlDecl raise {
  let sg = @engine.EvarMap::from_env(env)
  let r : Global = { glob: ConstRef(kn), inst, }
  let typ = qmono(cb.const_universes, inst, cb.const_type)
  let warn_info = () => {
    if !is_custom(r) {
      add_info_axiom(table.get_table(), r.glob)
    }
  }
  let warn_log = () => {
    if !@kernel.constant_has_body(cb) {
      add_log_axiom(table.get_table(), r.glob)
    }
  }
  let mk_typ_ax = () => {
    let n = type_scheme_nb_args(env, sg, typ)
    let ids = @list.List::repeat(n, anonymous_name)
    Dtype(r, ids, Taxiom)
  }
  let mk_typ = (c : @kernel.Constr) => {
    let (s, vl) = type_sign_vl(env, sg, typ)
    let db = db_from_sign(s)
    let t = extract_type_scheme(table, env, sg, db, c, s.length())
    Dtype(r, vl, t)
  }
  let mk_ax = () => {
    let t = extract_axiom(table, env, sg, kn, inst, typ)
    Dterm(r, MLaxiom(kn.to_string()), t)
  }
  let mk_def = (c : @kernel.Constr) => {
    let (e, t) = extract_std_constant(table, env, sg, kn, inst, c, typ)
    Dterm(r, e, t)
  }
  extr_singleton_handler(() => {
    match flag_of_type(env, sg, typ) {
      (Logic, TypeScheme) => {
        warn_log()
        let (_, vl) = type_sign_vl(env, sg, typ)
        Dtype(r, vl, Tdummy(Ktype))
      }
      (Logic, Default) => {
        warn_log()
        Dterm(r, MLdummy(Kprop), Tdummy(Kprop))
      }
      (Info, TypeScheme) =>
        match cb.const_body {
          Symbol(_) => {
            add_symbol(table.get_table(), r.glob)
            mk_typ_ax()
          }
          Primitive(_) | Undef(_) => {
            warn_info()
            mk_typ_ax()
          }
          Def(c) =>
            match @pretyping.PrimitiveProjections::find_opt(kn) {
              None => mk_typ(qmono(cb.const_universes, inst, c))
              Some(p) => {
                let body = fake_match_projection(env, p)
                let body = qmono(cb.const_universes, inst, body)
                mk_typ(body)
              }
            }
          OpaqueDef(c) => {
            add_opaque(table.get_table(), r.glob)
            if access_opaque() {
              mk_typ(get_opaque(cb.const_universes, inst, access, c))
            } else {
              mk_typ_ax()
            }
          }
        }
      (Info, Default) =>
        match cb.const_body {
          Symbol(_) => {
            add_symbol(table.get_table(), r.glob)
            mk_ax()
          }
          Primitive(_) | Undef(_) => {
            warn_info()
            mk_ax()
          }
          Def(c) =>
            match @pretyping.PrimitiveProjections::find_opt(kn) {
              None => mk_def(qmono(cb.const_universes, inst, c))
              Some(p) => {
                let body = fake_match_projection(env, p)
                mk_def(qmono(cb.const_universes, inst, body))
              }
            }
          OpaqueDef(c) => {
            add_opaque(table.get_table(), r.glob)
            if access_opaque() {
              mk_def(get_opaque(cb.const_universes, inst, access, c))
            } else {
              mk_ax()
            }
          }
        }
    }
  })
}

///|
/// [extract_constant_spec table env kn inst cb]
pub fn extract_constant_spec(
  table : State,
  env : @kernel.Env,
  kn : @kernel.Constant,
  inst : InfvInst,
  cb : @kernel.ConstantBody,
) -> MlSpec raise {
  let sg = @engine.EvarMap::from_env(env)
  let r : Global = { glob: ConstRef(kn), inst, }
  let typ = qmono(cb.const_universes, inst, cb.const_type)
  extr_singleton_handler(() => {
    match flag_of_type(env, sg, typ) {
      (Logic, TypeScheme) => {
        let (_, vl) = type_sign_vl(env, sg, typ)
        Stype(r, vl, Some(Tdummy(Ktype)))
      }
      (Logic, Default) => Sval(r, Tdummy(Kprop))
      (Info, TypeScheme) => {
        let (s, vl) = type_sign_vl(env, sg, typ)
        match cb.const_body {
          Undef(_) | OpaqueDef(_) | Primitive(_) | Symbol(_) =>
            Stype(r, vl, None)
          Def(body) => {
            let db = db_from_sign(s)
            let body = qmono(cb.const_universes, inst, body)
            let t = extract_type_scheme(table, env, sg, db, body, s.length())
            Stype(r, vl, Some(t))
          }
        }
      }
      (Info, Default) => {
        let t = record_constant_type(table, env, sg, kn, inst, Some(typ)).1
        Sval(r, extraction_type_expunge(table, env, t))
      }
    }
  })
}

///|
/// [extract_with_type table env sg c]: for extracting "module ... with
/// ..." declaration.
pub fn extract_with_type(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@list.List[String], MlType)? raise {
  extr_singleton_handler(() => {
    let typ = type_of(env, sg, c)
    match flag_of_type(env, sg, typ) {
      (Info, TypeScheme) => {
        let (s, vl) = type_sign_vl(env, sg, typ)
        let db = db_from_sign(s)
        let t = extract_type_scheme(table, env, sg, db, c, s.length())
        Some((vl, t))
      }
      _ => None
    }
  })
}

///|
/// [extract_constr table env sg c]: for Extraction Compute and Show
/// Extraction.
pub fn extract_constr(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  c : @kernel.Constr,
) -> (MlAst, MlType) raise {
  reset_meta_count()
  extr_singleton_handler(() => {
    let typ = type_of(env, sg, c)
    match flag_of_type(env, sg, typ) {
      (_, TypeScheme) => (MLdummy(Ktype), Tdummy(Ktype))
      (Logic, _) => (MLdummy(Kprop), Tdummy(Kprop))
      (Info, Default) => {
        let mlt = extract_type(
          table,
          env,
          sg,
          @list.List([]),
          1,
          typ,
          @list.List([]),
        )
        (
          extract_term(table, env, sg, Mlenv::empty(), mlt, c, @list.List([])),
          mlt,
        )
      }
    }
  })
}

///|
/// Not upstream (for the MoonBit backend): for the constructor [r], which
/// of the arguments bound by a pattern (the arguments that are not
/// implicit) survive in the extracted constructor type, as
/// [filter_extracted_constructor_types] decides. With [Extraction
/// Conservative Types], patterns and constructor applications keep the
/// logical arguments that the type drops.
pub fn extracted_constructor_mask(
  table : State,
  env : @kernel.Env,
  r : Global,
) -> Array[Bool] raise {
  guard r.glob is ConstructRef({ ind: { mind, idx: i, }, idx: j, }) else { [] }
  let ind = extract_ind(table, env, mind, r.inst)
  let implicits = implicits_of_global(r)
  let res = []
  for k, t in ind.ind_packets[i].ip_types[j - 1].to_array() {
    if !implicits.contains(1 + ind.ind_nparams + k) {
      res.push(!isTdummy(extr_expand(table, env, t)))
    }
  }
  res
}

///|
/// Extraction's [extract_inductive table env kn inst].
pub fn extraction_extract_inductive(
  table : State,
  env : @kernel.Env,
  kn : @kernel.MutInd,
  inst : InfvInst,
) -> MlInd raise {
  let ind = extract_ind(table, env, kn, inst)
  add_recursors(table.get_table(), env, kn)
  let f = (i : Int32, j : Int32, l : @list.List[MlType]) => {
    let r : Global = {
      glob: ConstructRef({ ind: { mind: kn, idx: i, }, idx: j + 1, }),
      inst,
    }
    filter_extracted_constructor_types(table, env, ind.ind_nparams, r, l)
  }
  let packets = ind.ind_packets.mapi((i, p) => {
    ..p,
    ip_types: p.ip_types.mapi((j, l) => f(i, j, l)),
  })
  { ..ind, ind_packets: packets, }
}

///|
/// [logical_decl d]: is a [ml_decl] logical ?
pub fn logical_decl(d : MlDecl) -> Bool {
  match d {
    Dterm(_, MLdummy(_), Tdummy(_)) => true
    Dtype(_, _, Tdummy(_)) => true
    Dfix(_, av, tv) => av.all(isMLdummy) && tv.all(isTdummy)
    Dind(i) => i.ind_packets.all(ip => ip.ip_logical)
    _ => false
  }
}

///|
/// [logical_spec s]: is a [ml_spec] logical ?
pub fn logical_spec(s : MlSpec) -> Bool {
  match s {
    Stype(_, _, Some(Tdummy(_))) => true
    Sval(_, Tdummy(_)) => true
    Sind(i) => i.ind_packets.all(ip => ip.ip_logical)
    _ => false
  }
}
