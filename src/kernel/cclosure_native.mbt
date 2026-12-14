// Reduction of primitive operations inside the closure machine
// (CClosure.FNativeEntries / FredNative) and eta-expansion of records
// (CClosure.eta_expand_ind_stack).

///|
fn fnative_construct(c : Constructor) -> FConstr {
  // All constructors used in primitive functions are relevant.
  { mark: Cstr, term: FConstruct(c, empty_instance, []), }
}

///|
fn fnative_const(c : Constant?, what : String) -> FConstr {
  match c {
    Some(c) => { mark: Ntrl, term: FFlex(ConstKey(c, empty_instance)), }
    None => abort("primitive reduction: \{what} not registered")
  }
}

///|
fn[A] retro_get(x : A?, what : String) -> A {
  match x {
    Some(v) => v
    None => abort("primitive reduction: \{what} not registered")
  }
}

///|
fn f_class(env : Env, i : Int32) -> FConstr {
  fnative_construct(retro_get(env.retroknowledge.retro_f_class, "f_class")[i])
}

///|
let fnative_entries : NativeEntries[FConstr] = {
  get_int: e => {
    match e.term {
      FInt(i) => Some(i)
      _ => abort("get_int")
    }
  },
  get_float: e => {
    match e.term {
      FFloat(f) => Some(f)
      _ => abort("get_float")
    }
  },
  get_string: e => {
    match e.term {
      FString(s) => Some(s)
      _ => abort("get_string")
    }
  },
  get_parray: e => {
    match e.term {
      FArray(_, t, _, lft) => Some((lft, t))
      _ => abort("get_parray")
    }
  },
  trivial_lift: n => n == 0,
  lift: (n, e) => lift_fconstr(n, e),
  mk_int: (env, i) => {
    ignore(fnative_const(env.retroknowledge.retro_int63, "int63"))
    { mark: Cstr, term: FInt(i), }
  },
  mk_float: (env, f) => {
    ignore(fnative_const(env.retroknowledge.retro_float64, "float64"))
    { mark: Cstr, term: FFloat(f), }
  },
  mk_string: (env, s) => {
    ignore(fnative_const(env.retroknowledge.retro_string, "string"))
    { mark: Cstr, term: FString(s), }
  },
  mk_bool: (env, b) => {
    let (ct, cf) = retro_get(env.retroknowledge.retro_bool, "bool")
    fnative_construct(if b { ct } else { cf })
  },
  mk_carry: (env, b, e) => {
    let (c0, c1) = retro_get(env.retroknowledge.retro_carry, "carry")
    let fint = fnative_const(env.retroknowledge.retro_int63, "int63")
    mk_fapp(fnative_construct(if b { c1 } else { c0 }), [fint, e])
  },
  mk_int_pair: (env, e1, e2) => {
    let p = retro_get(env.retroknowledge.retro_pair, "pair")
    let fint = fnative_const(env.retroknowledge.retro_int63, "int63")
    mk_fapp(fnative_construct(p), [fint, fint, e1, e2])
  },
  mk_float_int_pair: (env, f, i) => {
    let p = retro_get(env.retroknowledge.retro_pair, "pair")
    let fint = fnative_const(env.retroknowledge.retro_int63, "int63")
    let ffloat = fnative_const(env.retroknowledge.retro_float64, "float64")
    mk_fapp(fnative_construct(p), [ffloat, fint, f, i])
  },
  mk_lt: env => {
    fnative_construct(retro_get(env.retroknowledge.retro_cmp, "cmp").1)
  },
  mk_eq: env => {
    fnative_construct(retro_get(env.retroknowledge.retro_cmp, "cmp").0)
  },
  mk_gt: env => {
    fnative_construct(retro_get(env.retroknowledge.retro_cmp, "cmp").2)
  },
  mk_feq: env => {
    fnative_construct(retro_get(env.retroknowledge.retro_f_cmp, "f_cmp").0)
  },
  mk_flt: env => {
    fnative_construct(retro_get(env.retroknowledge.retro_f_cmp, "f_cmp").1)
  },
  mk_fgt: env => {
    fnative_construct(retro_get(env.retroknowledge.retro_f_cmp, "f_cmp").2)
  },
  mk_fnot_comparable: env => {
    fnative_construct(retro_get(env.retroknowledge.retro_f_cmp, "f_cmp").3)
  },
  mk_pnormal: env => f_class(env, 0),
  mk_nnormal: env => f_class(env, 1),
  mk_psubn: env => f_class(env, 2),
  mk_nsubn: env => f_class(env, 3),
  mk_pzero: env => f_class(env, 4),
  mk_nzero: env => f_class(env, 5),
  mk_pinf: env => f_class(env, 6),
  mk_ninf: env => f_class(env, 7),
  mk_nan: env => f_class(env, 8),
  mk_array: (env, u, t, ty) => {
    ignore(retro_get(env.retroknowledge.retro_array, "array"))
    { mark: Cstr, term: FArray(u, t, ty, 0), }
  },
}

///|
fn fred_prim(
  env : Env,
  op : CPrimitive,
  u : Instance,
  args : Array[FConstr],
) -> FConstr? {
  red_prim(fnative_entries, env, op, u, args)
}

///|
/// CClosure.eta_expand_ind_stack: stacks for the conversion of the eta
/// expansion of [m] (applied to [stk]), seen as an inhabitant of [ind], and
/// the constructor of [ind] applied to [args]. [None] when [ind] is not a
/// primitive record with eta, or the constructor is partially applied.
fn eta_expand_ind_stack(
  env : Env,
  ind : Inductive,
  u : Instance,
  args : Array[FConstr],
  m : FConstr,
  stk : Stack,
) -> (Stack, Stack)? {
  let mib = env.lookup_mind(ind.mind)
  let specif = (mib, mib.mind_packets[ind.idx])
  if !is_record_with_eta(specif, u) {
    return None
  }
  match inductive_make_projections(ind, mib) {
    None => abort("eta_expand_ind_stack")
    Some(projs) => {
      let pars = mib.mind_nparams
      let right = fapp_stack(m, stk)
      guard try_drop_parameters(pars, args) is Some(argss) else { return None }
      if projs.length() != argss.length() {
        return None
      }
      let hstack = projs.map(pr => {
        let (p, r) = pr
        {
          mark: Red,
          term: FProj(
            { repr: p, unfolded: true, },
            subst_instance_relevance(u, r),
            right,
          ),
        }
      })
      Some((@list.List([Zapp(argss)]), @list.List([Zapp(hstack)])))
    }
  }
}
