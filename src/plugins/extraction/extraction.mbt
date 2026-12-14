// Port of plugins/extraction/extraction.ml (+ extraction.mli), first part:
// flags and signatures, type variable contexts, the extraction of types
// and of inductive types. The extraction of terms and of constants is in
// extraction_part2.mbt.
//
// Deviations:
// - Names (see the naming convention in miniml.mbt). The [info], [scheme]
//   types are the private enums [ExtrInfo] ([Logic], [Info]) and
//   [ExtrScheme] ([TypeScheme], [Default]); [type_scheme_nb_args'] is
//   [type_scheme_nb_args_prime]; Extraction's [extract_inductive],
//   [type_expunge] and [type_expunge_from_sign] are
//   [extraction_extract_inductive], [extraction_type_expunge] and
//   [extraction_type_expunge_from_sign]; [expand] is [extr_expand];
//   [type2signature] / [type2sign] keep their names.
// - Exceptions. The private [exception I of inductive_kind] of the third
//   pass of [extract_really_ind] is an early [return] of the private
//   function [extr_ind_info] (nothing else is caught by its handler). The
//   private [exception NotDefault of kill_reason] is the result of
//   [check_default] ([Some reason] where OCaml raises [NotDefault reason]):
//   every handler of OCaml is just around a call of [check_default] whose
//   continuation cannot raise [NotDefault] (all the other calls of
//   [check_default] are under their own handler). The handlers of
//   [SingletonInductiveBecomesProp] (Retyping) look through located errors
//   ([extr_singleton_handler], PORTING.md, "Located errors").
//   [assert false] and the [assert]s abort; the [Not_found] of
//   [EConstr.lookup_rel] / [lookup_named] (an option here) and of
//   [Inductiveops.find_rectype] is [@clib.NotFound]; [List.combine]'s
//   [Invalid_argument] is [@clib.InvalidArgument]; the [Failure]s of
//   [List.hd], [List.chop], [List.firstn], [List.skipn], [List.lastn]
//   are [Failure]s with the same messages ([extr_*] helpers).
// - Names of kernel objects. [Constant.t] and [MutInd.t] are [KerName]s
//   with no user/canonical pair (PORTING.md, Kernel, "Names"):
//   [MutInd.canonical] and [MutInd.user] are the identity
//   ([extr_mutind_canonical], [extr_mutind_user]), so the aliasing case of
//   [extract_really_ind] ([Equiv]) never happens; [Constant.UserOrd.equal]
//   is the structural equality.
// - Evaluation order. OCaml's right-to-left evaluation of constructor
//   arguments is kept where it is observable (new metas, the caches of the
//   table): [make_mlargs] extracts the last arguments first; the
//   [List.fold_right] of [extract_type_app] and the recursion of
//   [filter_extracted_constructor_types] and [extract_type_cons] visit the
//   list from its end as OCaml does.
// - [Int.Map] (the [dbmap]s) is a sorted map, [Int.Set] a sorted set.

///|
/// The type [info]: [Logic] denotes a term of sort [Prop], or a type
/// scheme on sort [Prop]; [Info] is the opposite.
priv enum ExtrInfo {
  Logic
  Info
}

///|
/// The type [scheme]: [TypeScheme] denotes a type scheme, that is
/// something that will become a type after enough applications; [Default]
/// denotes the other cases.
priv enum ExtrScheme {
  TypeScheme
  Default
}

///|
/// [current_fixpoints]: a set of all fixpoint functions currently being
/// extracted.
let current_fixpoints : Ref[@list.List[@kernel.KerName]] = Ref(@list.List([]))

// NB: [type_of] and [sort_of] might raise [SingletonInductiveBecomesProp].
// This exception will be caught in late wrappers around the exported
// functions of this file, in order to display the location of the issue.

///|
/// [type_of env sg c]
fn type_of(
  env : @kernel.Env,
  sg : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let polyprop = lang() == Haskell
  @pretyping.get_type_of(polyprop~, env, sg, @engine.strip_outer_cast(sg, c))
}

///|
/// [sort_of env sg c]
fn sort_of(
  env : @kernel.Env,
  sg : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Quality raise {
  let polyprop = lang() == Haskell
  @pretyping.get_sort_quality_of(
    polyprop~,
    env,
    sg,
    @engine.strip_outer_cast(sg, c),
  )
}

// Generation of flags and signatures.

///|
/// [info_of_quality]
fn info_of_quality(q : @kernel.Quality) -> ExtrInfo {
  match q {
    QConstant(QSProp) | QConstant(QProp) => Logic
    QConstant(QType) | QVar(_) | QGlobal(_) => Info
  }
}

///|
/// [info_of_sort s]
fn info_of_sort(s : @kernel.Sort) -> ExtrInfo {
  info_of_quality(s.quality())
}

///|
/// [flag_of_type env sg t]: transforms a type [t] into a flag. Really
/// important function.
fn flag_of_type(
  env : @kernel.Env,
  sg : @engine.EvarMap,
  t : @kernel.Constr,
) -> (ExtrInfo, ExtrScheme) raise {
  let t = @pretyping.whd_all(env, sg, t)
  match @engine.kind(sg, t) {
    Prod(x, t, c) => flag_of_type(@engine.push_rel(LocalAssum(x, t), env), sg, c)
    Sort(s) => (info_of_sort(@engine.ESorts::kind(sg, s)), TypeScheme)
    _ => (info_of_quality(sort_of(env, sg, t)), Default)
  }
}

// Two particular cases of [flag_of_type].

///|
/// [is_default env sg t]
fn is_default(
  env : @kernel.Env,
  sg : @engine.EvarMap,
  t : @kernel.Constr,
) -> Bool raise {
  match flag_of_type(env, sg, t) {
    (Info, Default) => true
    _ => false
  }
}

///|
/// [check_default env sg t]: [Some reason] where OCaml raises
/// [NotDefault reason].
fn check_default(
  env : @kernel.Env,
  sg : @engine.EvarMap,
  t : @kernel.Constr,
) -> KillReason? raise {
  match flag_of_type(env, sg, t) {
    (_, TypeScheme) => Some(Ktype)
    (Logic, _) => Some(Kprop)
    _ => None
  }
}

///|
/// [is_info_scheme env sg t]
fn is_info_scheme(
  env : @kernel.Env,
  sg : @engine.EvarMap,
  t : @kernel.Constr,
) -> Bool raise {
  match flag_of_type(env, sg, t) {
    (Info, TypeScheme) => true
    _ => false
  }
}

///|
/// [push_rel_assum (n, t) env]
fn push_rel_assum(
  nt : (@kernel.BinderAnnot, @kernel.Constr),
  env : @kernel.Env,
) -> @kernel.Env {
  @engine.push_rel(LocalAssum(nt.0, nt.1), env)
}

///|
/// [push_rels_assum assums env]
fn push_rels_assum(
  assums : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  env : @kernel.Env,
) -> @kernel.Env {
  @engine.push_rel_context(
    { decls: assums.map(xt => @kernel.RelDecl::LocalAssum(xt.0, xt.1)) },
    env,
  )
}

///|
/// [qmono uctx inst lconstr]
fn qmono(
  uctx : @kernel.Universes,
  inst : InfvInst,
  lconstr : @kernel.Constr,
) -> @kernel.Constr {
  match uctx {
    Monomorphic => @engine.of_constr(lconstr)
    Polymorphic(uctx) => {
      let inst = InfvInst::instantiate(uctx, inst)
      let lconstr = @kernel.subst_instance_constr(inst, lconstr)
      @engine.of_constr(lconstr)
    }
  }
}

///|
/// [get_opaque uctx inst access c]
fn get_opaque(
  uctx : @kernel.Universes,
  inst : InfvInst,
  access : @library.IndirectAccessor,
  c : @kernel.OpaqueProof,
) -> @kernel.Constr raise {
  qmono(uctx, inst, @library.Global::force_proof(access, c).0)
}

///|
/// [applistc c args]
fn applistc(
  c : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> @kernel.Constr {
  @engine.mk_app_e(c, args.to_array())
}

///|
/// [push_rec_types (lna, typarray, _) env]: same as
/// [Environ.push_rec_types], but for [EConstr.t].
fn push_rec_types(recd : @kernel.RecDecl, env : @kernel.Env) -> @kernel.Env {
  let ctxt = recd.names.mapi((i, na) => @kernel.RelDecl::LocalAssum(
    na,
    @engine.Vars::lift(i, recd.types[i]),
  ))
  ctxt.fold(init=env, (e, assum) => @engine.push_rel(assum, e))
}

///|
/// [nb_lam sg c]: same as [Termops.nb_lam], but for [EConstr.t].
fn nb_lam(sg : @engine.EvarMap, c : @kernel.Constr) -> Int {
  @engine.decompose_lambda_e(sg, c).0.length()
}

///|
/// [decompose_lambda_n sg n c]: same as [Term.decompose_lambda_n] but for
/// [EConstr.t].
fn decompose_lambda_n(
  sg : @engine.EvarMap,
  n : Int,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) raise {
  fn lamdec_rec(
    l : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
    n : Int,
    c : @kernel.Constr,
  ) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) raise {
    if n <= 0 {
      (l, c)
    } else {
      match @engine.kind(sg, c) {
        Lambda(x, t, c) => lamdec_rec(l.prepend((x, t)), n - 1, c)
        Cast(c, _, _) => lamdec_rec(l, n, c)
        _ => raise @clib.NotFound
      }
    }
  }

  lamdec_rec(@list.List([]), n, c)
}

///|
/// [type_sign env sg c]: generates a signature aimed at treating a type
/// application.
fn type_sign(
  env : @kernel.Env,
  sg : @engine.EvarMap,
  c : @kernel.Constr,
) -> Signature raise {
  match @engine.kind(sg, @pretyping.whd_all(env, sg, c)) {
    Prod(n, t, d) => {
      let s = if is_info_scheme(env, sg, t) { Keep } else { Kill(Kprop) }
      type_sign(push_rel_assum((n, t), env), sg, d).prepend(s)
    }
    _ => @list.List([])
  }
}

///|
/// [type_scheme_nb_args env sg c]
fn type_scheme_nb_args(
  env : @kernel.Env,
  sg : @engine.EvarMap,
  c : @kernel.Constr,
) -> Int raise {
  match @engine.kind(sg, @pretyping.whd_all(env, sg, c)) {
    Prod(n, t, d) => {
      let n_ = type_scheme_nb_args(push_rel_assum((n, t), env), sg, d)
      if is_info_scheme(env, sg, t) {
        n_ + 1
      } else {
        n_
      }
    }
    _ => 0
  }
}

///|
/// [type_scheme_nb_args' env c]
fn type_scheme_nb_args_prime(env : @kernel.Env, c : @kernel.Constr) -> Int raise {
  type_scheme_nb_args(
    env,
    @engine.EvarMap::from_env(env),
    @engine.of_constr(c),
  )
}

///|
/// [let _ = Hook.set type_scheme_nb_args_hook type_scheme_nb_args'] (run
/// by init_order.mbt).
fn init_extraction() -> Unit {
  set_type_scheme_nb_args_hook((env, c) => type_scheme_nb_args_prime(env, c))
}

// [type_sign_vl] does the same, plus a type var list.

///|
/// [make_typvar n vl]: when generating type variables, we avoid any ' in
/// their names (otherwise this may cause a lexer conflict in ocaml with
/// 'a). We also get rid of unicode characters. Anyway, since type
/// variables are local, the created name is just a matter of taste... See
/// also Bug #3227.
fn make_typvar(n : @kernel.Name, vl : @list.List[String]) -> String {
  let id = id_of_name(n)
  let id_ = if !id.contains_char('\'') && @clib.Unicode::is_basic_ascii(id) {
    id
  } else {
    id_of_name(Anonymous)
  }
  let vl = vl.fold(init=@sorted_set.SortedSet::empty(), (s, x) => s.insert(x))
  @engine.next_ident_away(id_, vl)
}

///|
/// [type_sign_vl env sg c]
fn type_sign_vl(
  env : @kernel.Env,
  sg : @engine.EvarMap,
  c : @kernel.Constr,
) -> (Signature, @list.List[String]) raise {
  match @engine.kind(sg, @pretyping.whd_all(env, sg, c)) {
    Prod(n, t, d) => {
      let (s, vl) = type_sign_vl(push_rel_assum((n, t), env), sg, d)
      if !is_info_scheme(env, sg, t) {
        (s.prepend(Kill(Kprop)), vl)
      } else {
        (s.prepend(Keep), vl.prepend(make_typvar(n.name, vl)))
      }
    }
    _ => (@list.List([]), @list.List([]))
  }
}

///|
/// [nb_default_params env sg c]
fn nb_default_params(
  env : @kernel.Env,
  sg : @engine.EvarMap,
  c : @kernel.Constr,
) -> Int raise {
  match @engine.kind(sg, @pretyping.whd_all(env, sg, c)) {
    Prod(n, t, d) => {
      let n_ = nb_default_params(push_rel_assum((n, t), env), sg, d)
      if is_default(env, sg, t) {
        n_ + 1
      } else {
        n_
      }
    }
    _ => 0
  }
}

///|
/// [sign_with_implicits r s nb_params]: enriching a signature with
/// implicit information.
fn sign_with_implicits(r : Global, s : Signature, nb_params : Int) -> Signature {
  let implicits = implicits_of_global(r)
  fn add_impl(i : Int, s : Signature) -> Signature {
    match s {
      Empty => @list.List([])
      More(Keep, tail=s) if implicits.contains(i) =>
        add_impl(i + 1, s).prepend(Kill(Kimplicit(r, i)))
      More(sign, tail=s) => add_impl(i + 1, s).prepend(sign)
    }
  }

  add_impl(1 + nb_params, s)
}

// Management of type variable contexts.
//
// A De Bruijn variable context (db) is a context for translating Rocq
// [Rel] into ML type [Tvar].

///|
/// [db_from_sign s]: from a type signature toward a type variable context
/// (db).
fn db_from_sign(s : Signature) -> @list.List[Int] {
  fn make(i : Int, acc : @list.List[Int], s : Signature) -> @list.List[Int] {
    match s {
      Empty => acc
      More(Keep, tail=l) => make(i + 1, acc.prepend(i), l)
      More(Kill(_), tail=l) => make(i, acc.prepend(0), l)
    }
  }

  make(1, @list.List([]), s)
}

///|
/// [db_from_ind dbmap i]: create a type variable context from indications
/// taken from an inductive type (see just below).
fn db_from_ind(dbmap : @sorted_map.SortedMap[Int, Int], i : Int) -> @list.List[Int] {
  if i == 0 {
    @list.List([])
  } else {
    let j = match dbmap.get(i) {
      Some(j) => j
      None => 0
    }
    db_from_ind(dbmap, i - 1).prepend(j)
  }
}

///|
/// [parse_ind_args si args relmax]: builds a map: [i->j] iff the i-th
/// Rocq argument of a constructor corresponds to the j-th type var of the
/// ML inductive. [si] is the signature of the inductive, [i] the counter
/// of Rocq args for [(I args)], [j] the counter of ML type vars, [relmax]
/// the total args number of the constructor.
fn parse_ind_args(
  si : Signature,
  args : Array[@kernel.Constr],
  relmax : Int,
) -> @sorted_map.SortedMap[Int, Int] {
  fn parse(i : Int, j : Int, s : Signature) -> @sorted_map.SortedMap[Int, Int] {
    match s {
      Empty => @sorted_map.SortedMap::empty()
      More(Kill(_), tail=s) => parse(i + 1, j, s)
      More(Keep, tail=s) =>
        match args[i - 1] {
          Rel(k) => parse(i + 1, j + 1, s).insert(relmax + 1 - k, j)
          _ => parse(i + 1, j + 1, s)
        }
    }
  }

  parse(1, 1, si)
}

///|
/// [relevance_of_projection_repr mip p]
fn relevance_of_projection_repr(
  mip : @kernel.OneInductiveBody,
  p : @kernel.ProjRepr,
) -> @kernel.Relevance raise {
  match mip.mind_record {
    NotRecord | FakeRecord =>
      @lib.anomaly(
        label="relevance_of_projection",
        @lib.str("not a projection"),
      )
    PrimRecord(relevances~, ..) => relevances[p.arg]
  }
}

///|
/// [fake_match_projection env p]: because of automatic unboxing the easy
/// way [mk_def c] on the constant body of primitive projections doesn't
/// work. We pretend that they are implemented by matches until someone
/// figures out how to clean it up (test with #4710 when working on this).
fn fake_match_projection(
  env : @kernel.Env,
  p : @kernel.ProjRepr,
) -> @kernel.Constr raise {
  let ind = p.ind
  let proj_arg = p.arg
  let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
  let u = @kernel.make_abstract_instance(
    @kernel.inductive_polymorphic_context(mib),
  )
  let indu : @kernel.Constr = Ind(ind, u)
  let (ctx, paramslet) = {
    let ntypes = mib.mind_packets.length()
    let subst : Array[@kernel.Constr] = Array::makei(ntypes, i => Ind(
      { mind: ind.mind, idx: ntypes - i - 1 },
      u,
    ))
    let (ctx, cty) = mip.mind_nf_lc[0]
    let cty = @kernel.it_mk_prod_or_letin(cty, ctx)
    let (rctx, _) = @kernel.decompose_prod_decls(@kernel.substl(subst, cty))
    let (a, b) = extr_chop(mip.mind_consnrealdecls[0], rctx.decls)
    (({ decls: a } : @kernel.RelContext), ({ decls: b } : @kernel.RelContext))
  }
  let ci : @kernel.CaseInfo = {
    ind,
    npar: mib.mind_nparams,
    cstr_ndecls: mip.mind_consnrealdecls,
    cstr_nargs: mip.mind_consnrealargs,
    style: LetStyle,
  }
  let relevance = relevance_of_projection_repr(mip, p)
  let x : @kernel.BinderAnnot = match mip.mind_record {
    NotRecord | FakeRecord => abort("fake_match_projection: assert false")
    PrimRecord(id~, ..) => { name: Name(id), relevance: mip.mind_relevance }
  }
  let indty = @kernel.mk_app(indu, paramslet.instance(0))
  fn fold(
    arg : Int,
    j : Int,
    subst : @list.List[@kernel.Constr],
    l : @list.List[@kernel.RelDecl],
  ) -> @kernel.Constr {
    match l {
      Empty => abort("fake_match_projection: assert false")
      More(LocalAssum(na, ty), tail=rem) => {
        let ty = @kernel.substl(subst.to_array(), @kernel.liftn(1, j, ty))
        if arg != proj_arg {
          let kn : @kernel.ProjRepr = {
            ind,
            npars: mib.mind_nparams,
            arg,
          }
          fold(
            arg + 1,
            j + 1,
            subst.prepend(Proj({ repr: kn, unfolded: false }, na.relevance, Rel(1))),
            rem,
          )
        } else {
          let p : (Array[@kernel.BinderAnnot], @kernel.Constr) = (
            [x],
            @kernel.liftn(1, 2, ty),
          )
          let branch : @kernel.CaseBranch = {
            let nas = ctx.decls.rev_map(d => d.annot()).to_array()
            { names: nas, body: Rel(ctx.length() - (j - 1)) }
          }
          let params = paramslet.instance(1)
          let body : @kernel.Constr = Case(
            ci,
            u,
            params,
            { names: p.0, body: p.1, relevance },
            NoInvert,
            Rel(1),
            [branch],
          )
          @kernel.it_mk_lambda_or_letin(
            Lambda(x, indty, body),
            mib.mind_params_ctxt,
          )
        }
      }
      More(LocalDef(_, c, _), tail=rem) => {
        let c = @kernel.liftn(1, j, c)
        let c1 = @kernel.substl(subst.to_array(), c)
        fold(arg, j + 1, subst.prepend(c1), rem)
      }
    }
  }

  fold(0, 1, @list.List([]), ctx.decls.rev())
}

// Extraction of a type.
//
// [extract_type env db c args] is used to produce an ML type from the
// coq term [(c args)], which is supposed to be a Rocq type.
//
// [db] is a context for translating Rocq [Rel] into ML type [Tvar].
//
// [j] stands for the next ML type var. [j=0] means we do not generate ML
// type var anymore (in subterms for example).

///|
/// [extract_type table env sg db j c args]
fn extract_type(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  db : @list.List[Int],
  j : Int,
  c : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> MlType raise {
  let k = @engine.kind(sg, @pretyping.whd_betaiotazeta(env, sg, c))
  match k {
    App(d, args_) =>
      // We just accumulate the arguments.
      extract_type(table, env, sg, db, j, d, @list.List(args_).concat(args))
    Lambda(_, _, d) =>
      match args {
        Empty => abort("extract_type: assert false") // A lambda cannot be a type.
        More(a, tail=args) =>
          extract_type(table, env, sg, db, j, @engine.Vars::subst1(a, d), args)
      }
    Prod(n, t, d) => {
      guard args.is_empty() else { abort("extract_type: assert failure") }
      let env_ = push_rel_assum((n, t), env)
      match flag_of_type(env, sg, t) {
        (Info, Default) => {
          // Standard case: two [extract_type] ...
          let mld = extract_type(
            table,
            env_,
            sg,
            db.prepend(0),
            j,
            d,
            @list.List([]),
          )
          match extr_expand(table, env, mld) {
            Tdummy(d) => Tdummy(d)
            _ =>
              Tarr(
                extract_type(table, env, sg, db, 0, t, @list.List([])),
                mld,
              )
          }
        }
        (Info, TypeScheme) if j > 0 => {
          // A new type var.
          let mld = extract_type(
            table,
            env_,
            sg,
            db.prepend(j),
            j + 1,
            d,
            @list.List([]),
          )
          match extr_expand(table, env, mld) {
            Tdummy(d) => Tdummy(d)
            _ => Tarr(Tdummy(Ktype), mld)
          }
        }
        (_, lvl) => {
          let mld = extract_type(
            table,
            env_,
            sg,
            db.prepend(0),
            j,
            d,
            @list.List([]),
          )
          match extr_expand(table, env, mld) {
            Tdummy(d) => Tdummy(d)
            _ => {
              let reason = if lvl is TypeScheme { Ktype } else { Kprop }
              Tarr(Tdummy(reason), mld)
            }
          }
        }
      }
    }
    Sort(_) => Tdummy(Ktype) // The two logical cases.
    _ =>
      if info_of_quality(sort_of(env, sg, applistc(c, args))) is Logic {
        Tdummy(Kprop)
      } else {
        extract_type_other(table, env, sg, db, j, k, args)
      }
  }
}

///|
/// The cases of [extract_type] after the logical one (the reduced head
/// [k] is not an application, a lambda, a product nor a sort).
fn extract_type_other(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  db : @list.List[Int],
  j : Int,
  k : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> MlType raise {
  match k {
    Rel(n) =>
      match @engine.lookup_rel(n, env) {
        None => raise @clib.NotFound
        Some(LocalDef(_, t, _)) =>
          extract_type(table, env, sg, db, j, @engine.Vars::lift(n, t), args)
        Some(_) =>
          // Asks [db] a translation for [n].
          if n > db.length() {
            Tunknown
          } else {
            let n_ = db.nth(n - 1).unwrap()
            if n_ == 0 {
              Tunknown
            } else {
              Tvar(n_)
            }
          }
      }
    Const(kn, u) => {
      let inst = InfvInst::ground(@engine.EInstance::kind(sg, u))
      let r : Global = { glob: ConstRef(kn), inst }
      let typ = type_of(env, sg, @engine.mk_const_u(kn, u))
      match flag_of_type(env, sg, typ) {
        (Logic, _) => abort("extract_type: assert false") // Cf. logical cases above
        (Info, TypeScheme) => {
          let mlt = extract_type_app(
            table,
            env,
            sg,
            db,
            (r, type_sign(env, sg, typ)),
            args,
          )
          mlt
        }
        (Info, Default) => {
          // Not an ML type, for example [(c:forall X, X->X) Type nat]
          let cb = env.lookup_constant(kn)
          match cb.const_body {
            Undef(_) | OpaqueDef(_) | Primitive(_) | Symbol(_) => Tunknown // Brutal approx ...
            Def(lbody) => {
              // We try to reduce.
              let newc = applistc(qmono(cb.const_universes, inst, lbody), args)
              extract_type(table, env, sg, db, j, newc, @list.List([]))
            }
          }
        }
      }
    }
    Ind(ind, u) => {
      let inst = InfvInst::ground(@engine.EInstance::kind(sg, u))
      let r : Global = { glob: IndRef(ind), inst }
      let s = extract_ind(table, env, ind.mind, inst).ind_packets[ind.idx].ip_sign
      extract_type_app(table, env, sg, db, (r, s), args)
    }
    Proj(p, r, t) =>
      // Let's try to reduce, if it hasn't already been done.
      if p.unfolded {
        Tunknown
      } else {
        extract_type(table, env, sg, db, j, Proj(p.unfold(), r, t), args)
      }
    Case(_) | Fix(_) | CoFix(_) => Tunknown
    Evar(_) | Meta(_) => Taxiom // only possible during Show Extraction
    Var(v) =>
      // For Show Extraction
      match @engine.lookup_named(v, env) {
        None => raise @clib.NotFound
        Some(NLocalDef(_, _, body, _)) =>
          extract_type(
            table,
            env,
            sg,
            db,
            j,
            @engine.applist(body, args),
            @list.List([]),
          )
        Some(NLocalAssum(_, _, ty)) => {
          let r : Global = { glob: VarRef(v), inst: InfvInst::empty() }
          match flag_of_type(env, sg, ty) {
            (Logic, _) => abort("extract_type: assert false") // Cf. logical cases above
            (Info, TypeScheme) =>
              extract_type_app(
                table,
                env,
                sg,
                db,
                (r, type_sign(env, sg, ty)),
                args,
              )
            (Info, Default) => Tunknown
          }
        }
      }
    Cast(_)
    | LetIn(_)
    | Construct(_)
    | Int(_)
    | Float(_)
    | String(_)
    | Array(_)
    | App(_)
    | Lambda(_)
    | Prod(_)
    | Sort(_) => abort("extract_type: assert false")
  }
}

///|
/// [extract_type_app table env sg db (r, s) args]: auxiliary function
/// dealing with type application. Precondition: [r] is a type scheme
/// represented by the signature [s], and is completely applied:
/// [List.length args = List.length s].
fn extract_type_app(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  db : @list.List[Int],
  rs : (Global, Signature),
  args : @list.List[@kernel.Constr],
) -> MlType raise {
  let (r, s) = rs
  // [List.fold_right]: from the last argument to the first
  let bcs = extr_combine(s, args).to_array()
  let mut ml_args = @list.List([])
  for k = bcs.length() - 1; k >= 0; k = k - 1 {
    let (b, c) = bcs[k]
    if b is Keep {
      let p = @pretyping.whd_decompose_prod(env, sg, type_of(env, sg, c)).0.length()
      let db = extr_iterate((l : @list.List[Int]) => l.prepend(0), p, db)
      ml_args = ml_args.prepend(extract_type_scheme(table, env, sg, db, c, p))
    }
  }
  Tglob(r, ml_args)
}

// Extraction of a type scheme.
//
// [extract_type_scheme env db c p] works on a Rocq term [c] which is an
// informative type scheme. It means that [c] is not a Rocq type, but will
// be when applied to sufficiently many arguments ([p] in fact). This
// function decomposes p lambdas, with eta-expansion if needed.
//
// [db] is a context for translating Rocq [Rel] into ML type [Tvar].

///|
/// [extract_type_scheme table env sg db c p]
fn extract_type_scheme(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  db : @list.List[Int],
  c : @kernel.Constr,
  p : Int,
) -> MlType raise {
  if p == 0 {
    extract_type(table, env, sg, db, 0, c, @list.List([]))
  } else {
    let c = @pretyping.whd_betaiotazeta(env, sg, c)
    match @engine.kind(sg, c) {
      Lambda(n, t, d) =>
        extract_type_scheme(
          table,
          push_rel_assum((n, t), env),
          sg,
          db,
          d,
          p - 1,
        )
      _ => {
        let rels = @pretyping.whd_decompose_prod(env, sg, type_of(env, sg, c)).0
        let env = push_rels_assum(rels, env)
        let eta_args = extr_interval(1, p).rev_map(i => @engine.mk_rel(i))
        extract_type(table, env, sg, db, 0, @engine.Vars::lift(p, c), eta_args)
      }
    }
  }
}

// Extraction of an inductive type.

///|
/// [extract_ind table env kn inst]: first, a version with cache ([kn] is
/// supposed to be in long form).
fn extract_ind(
  table : State,
  env : @kernel.Env,
  kn : @kernel.KerName,
  inst : InfvInst,
) -> MlInd raise {
  let mib = env.lookup_mind(kn)
  match lookup_ind(table.get_table(), kn, inst, mib) {
    Some(ml_ind) => ml_ind
    None =>
      extr_singleton_handler(() => extract_really_ind(table, env, kn, inst, mib))
  }
}

///|
/// [MutInd.canonical kn]: the identity (no user/canonical pair).
fn extr_mutind_canonical(kn : @kernel.KerName) -> @kernel.KerName {
  kn
}

///|
/// [MutInd.user kn]: the identity (no user/canonical pair).
fn extr_mutind_user(kn : @kernel.KerName) -> @kernel.KerName {
  kn
}

///|
/// [extract_really_ind table env kn inst mib]: then the real function.
fn extract_really_ind(
  table : State,
  env : @kernel.Env,
  kn : @kernel.KerName,
  inst : InfvInst,
  mib : @kernel.MutualInductiveBody,
) -> MlInd raise {
  // First, if this inductive is aliased via a Module, we process the
  // original inductive if possible. When at toplevel of the monolithic
  // case, we cannot do much (cf Vector and bug #2570)
  let equiv = if lang() != Ocaml ||
    (!table.get_modular() && at_toplevel(kn.modpath)) ||
    extr_mutind_canonical(kn) == extr_mutind_user(kn) {
    NoEquiv
  } else {
    ignore(extract_ind(table, env, extr_mutind_canonical(kn), inst))
    Equiv(extr_mutind_canonical(kn))
  }
  let (env, u) = match mib.mind_universes {
    Monomorphic => (env, @kernel.empty_instance)
    Polymorphic(uctx) =>
      // FIXME: we should probably push the levels
      (env, InfvInst::instantiate(uctx, inst))
  }
  // Everything concerning parameters.
  // We do that first, since they are common to all the [mib].
  let mip0 = mib.mind_packets[0]
  let ndecls = mib.mind_params_ctxt.length()
  let npar = mib.mind_nparams
  let epar = env.push_rel_context(
    @kernel.subst_instance_context(u, mib.mind_params_ctxt),
  )
  let sg = @engine.EvarMap::from_env(env)
  // First pass: we store inductive signatures together with
  // their type var list.
  let packets = mib.mind_packets.mapi((i, mip) => {
    let ar = @kernel.type_of_inductive((mib, mip), u)
    let ar = @engine.of_constr(ar)
    let info = flag_of_type(env, sg, ar).0 is Info
    let (s, v) = if info {
      type_sign_vl(env, sg, ar)
    } else {
      (@list.List([]), @list.List([]))
    }
    let ncons = mip.mind_nf_lc.length()
    let t : Array[@list.List[MlType]] = Array::make(ncons, @list.List([]))
    let p : MlIndPacket = {
      ip_typename: mip.mind_typename,
      ip_typename_ref: { glob: IndRef({ mind: kn, idx: i }), inst },
      ip_consnames: mip.mind_consnames,
      ip_consnames_ref: Array::makei(ncons, j => {
        glob: ConstructRef({ ind: { mind: kn, idx: i }, idx: j + 1 }),
        inst,
      }),
      ip_logical: !info,
      ip_sign: s,
      ip_vars: v,
      ip_types: t,
    }
    (p, u)
  })
  add_ind(table.get_table(), kn, inst, mib, {
    ind_kind: Standard,
    ind_nparams: npar,
    ind_packets: packets.map(pu => pu.0),
    ind_equiv: equiv,
  })
  // Second pass: we extract constructors
  for i, pu in packets {
    let (p, u) = pu
    if !p.ip_logical {
      let types = @kernel.arities_of_constructors(
        { mind: kn, idx: i },
        u,
        (mib, mib.mind_packets[i]),
      )
      for j in 0..<types.length() {
        let t = @kernel.decompose_prod_n_decls(ndecls, types[j]).1
        let (prods, head) = epar.whd_decompose_prod(t)
        let nprods = prods.length()
        let args = match head {
          App(_, args) => args // [Constr.kind f = Ind ip]
          _ => []
        }
        let dbmap = parse_ind_args(p.ip_sign, args, nprods + ndecls)
        let db = db_from_ind(dbmap, ndecls)
        p.ip_types[j] = extract_type_cons(
          table,
          epar,
          sg,
          db,
          dbmap,
          @engine.of_constr(t),
          ndecls + 1,
        )
      }
    }
  }
  // Third pass: we determine special cases.
  let ind_info = extr_ind_info(table, env, kn, inst, mib, mip0, npar, sg, packets)
  let i : MlInd = {
    ind_kind: ind_info,
    ind_nparams: npar,
    ind_packets: packets.map(pu => pu.0),
    ind_equiv: equiv,
  }
  add_ind(table.get_table(), kn, inst, mib, i)
  add_inductive_kind(table.get_table(), kn, inst, i.ind_kind)
  i
}

///|
/// The third pass of [extract_really_ind] (the [try ... with (I info) ->
/// info] block; [raise (I info)] is [return info]).
fn extr_ind_info(
  table : State,
  env : @kernel.Env,
  kn : @kernel.KerName,
  inst : InfvInst,
  mib : @kernel.MutualInductiveBody,
  mip0 : @kernel.OneInductiveBody,
  npar : Int,
  sg : @engine.EvarMap,
  packets : Array[(MlIndPacket, @kernel.Instance)],
) -> InductiveKind raise {
  let ip : @kernel.Inductive = { mind: kn, idx: 0 }
  let r : Global = { glob: IndRef(ip), inst }
  if is_custom(r) {
    return Standard
  }
  if mib.mind_finite is CoFinite {
    return Coinductive
  }
  if mib.mind_packets.length() != 1 {
    return Standard
  }
  let (p, u) = packets[0]
  if p.ip_logical {
    return Standard
  }
  if p.ip_types.length() != 1 {
    return Standard
  }
  let typ = p.ip_types[0]
  let gcstr = p.ip_consnames_ref[0]
  let l = if conservative_types() {
    @list.List([])
  } else {
    filter_extracted_constructor_types(table, env, npar, gcstr, typ)
  }
  if l.is_empty() {
    return Standard
  }
  if mip0.mind_record is NotRecord {
    if !keep_singleton() &&
      l.length() == 1 &&
      !type_mem_kn(kn, extr_hd(l)) {
      return Singleton
    } else {
      return Standard
    }
  }
  // Now we're sure it's a record.
  // First, we find its field names.
  fn names_prod(t : @kernel.Constr) -> @list.List[@kernel.BinderAnnot] {
    match t {
      Prod(n, _, t) => names_prod(t).prepend(n)
      LetIn(_, _, _, t) => names_prod(t)
      Cast(t, _, _) => names_prod(t)
      _ => @list.List([])
    }
  }

  let field_names = extr_skipn(
    mib.mind_nparams,
    names_prod(mip0.mind_user_lc[0]),
  )
  guard field_names.length() == typ.length() else {
    abort("extract_really_ind: assert failure")
  }
  let mp = kn.modpath
  let implicits = implicits_of_global(gcstr)
  let ty = @kernel.type_of_inductive((mib, mip0), u)
  let nparams = nb_default_params(env, sg, @engine.of_constr(ty))
  fn select_fields(
    i : Int,
    l : @list.List[@kernel.BinderAnnot],
    typs : @list.List[MlType],
  ) -> @list.List[Global?] raise {
    match (l, typs) {
      (Empty, Empty) => @list.List([])
      (More(_, tail=l), More(typ, tail=typs)) if isTdummy(
          extr_expand(table, env, typ),
        ) ||
        implicits.contains(i) => select_fields(i + 1, l, typs)
      (More({ name: Anonymous, .. }, tail=l), More(_, tail=typs)) =>
        select_fields(i + 1, l, typs).prepend(None)
      (More({ name: Name(id), .. }, tail=l), More(typ, tail=typs)) => {
        let knp = @kernel.KerName::make(mp, id)
        // Is it safe to use [id] for projections [foo.id] ?
        if type2signature(table, env, typ).all(s => s is Keep) {
          // for OCaml inlining:
          add_projection(table.get_table(), nparams, knp, ip)
        }
        select_fields(i + 1, l, typs).prepend(
          Some({ glob: ConstRef(knp), inst }),
        )
      }
      _ => abort("extract_really_ind: assert false")
    }
  }

  let field_glob = select_fields(1 + npar, field_names, typ)
  if !keep_singleton() && l.length() == 1 && !type_mem_kn(kn, extr_hd(l)) {
    Singleton // in passing, we registered the (identity) projection
  } else {
    Record(field_glob)
  }
}

///|
/// [extract_type_cons table env sg db dbmap c i]: extracts the type of an
/// inductive constructor toward the corresponding list of ML types.
/// - [db] is a context for translating Rocq [Rel] into ML type [Tvar]
/// - [dbmap] is a translation map (produced by a call to
///   [parse_in_args])
/// - [i] is the rank of the current product (initially [params_nb+1])
fn extract_type_cons(
  table : State,
  env : @kernel.Env,
  sg : @engine.EvarMap,
  db : @list.List[Int],
  dbmap : @sorted_map.SortedMap[Int, Int],
  c : @kernel.Constr,
  i : Int,
) -> @list.List[MlType] raise {
  match @engine.kind(sg, @pretyping.whd_all(env, sg, c)) {
    Prod(n, t, d) => {
      let env_ = push_rel_assum((n, t), env)
      let db_ = db.prepend(
        match dbmap.get(i) {
          Some(j) => j
          None => 0
        },
      )
      let l = extract_type_cons(table, env_, sg, db_, dbmap, d, i + 1)
      l.prepend(extract_type(table, env, sg, db, 0, t, @list.List([])))
    }
    _ => @list.List([])
  }
}

///|
/// [mlt_env table env r]: recording the ML type abbreviation of a Rocq
/// type scheme constant.
fn mlt_env(table : State, env : @kernel.Env, r : Global) -> MlType? raise {
  match r.glob {
    IndRef(_) | ConstructRef(_) | VarRef(_) => None
    ConstRef(kn) => {
      let cb = env.lookup_constant(kn)
      match cb.const_body {
        Undef(_) | OpaqueDef(_) | Primitive(_) | Symbol(_) => None
        Def(l_body) =>
          match lookup_typedef(table.get_table(), kn, r.inst, cb) {
            Some(_) as o => o
            None => {
              let sg = @engine.EvarMap::from_env(env)
              let typ = @engine.of_constr(cb.const_type)
              // FIXME not sure if we should instantiate univs here
              match flag_of_type(env, sg, typ) {
                (Info, TypeScheme) => {
                  let body = qmono(cb.const_universes, r.inst, l_body)
                  let s = type_sign(env, sg, typ)
                  let db = db_from_sign(s)
                  let t = extract_type_scheme(
                    table,
                    env,
                    sg,
                    db,
                    body,
                    s.length(),
                  )
                  add_typedef(table.get_table(), kn, r.inst, cb, t)
                  Some(t)
                }
                _ => None
              }
            }
          }
      }
    }
  }
}

///|
/// [expand table env]: [type_expand (mlt_env table env)].
fn extr_expand(table : State, env : @kernel.Env, t : MlType) -> MlType raise {
  mlutil_type_expand(r => mlt_env(table, env, r), t)
}

///|
/// [filter_extracted_constructor_types table env ind_nparams r types]:
/// filter constructor arguments that are removed from the extracted type.
/// [ind_nparams] accounts for the inductive parameters in constructor
/// argument numbers used by [Extraction Implicit].
fn filter_extracted_constructor_types(
  table : State,
  env : @kernel.Env,
  ind_nparams : Int,
  r : Global,
  types : @list.List[MlType],
) -> @list.List[MlType] raise {
  let implicits = implicits_of_global(r)
  fn filter(i : Int, l : @list.List[MlType]) -> @list.List[MlType] raise {
    match l {
      Empty => @list.List([])
      More(t, tail=l) => {
        let l_ = filter(i + 1, l)
        if isTdummy(extr_expand(table, env, t)) || implicits.contains(i) {
          l_
        } else {
          l_.prepend(t)
        }
      }
    }
  }

  filter(1 + ind_nparams, types)
}

///|
/// [type2signature table env]: [type_to_signature (mlt_env table env)].
fn type2signature(
  table : State,
  env : @kernel.Env,
  t : MlType,
) -> Signature raise {
  type_to_signature(r => mlt_env(table, env, r), t)
}

///|
/// [type2sign table env]: [type_to_sign (mlt_env table env)].
fn type2sign(table : State, env : @kernel.Env, t : MlType) -> Sign raise {
  type_to_sign(r => mlt_env(table, env, r), t)
}

///|
/// Extraction's [type_expunge table env]: [Mlutil.type_expunge (mlt_env
/// table env)].
fn extraction_type_expunge(
  table : State,
  env : @kernel.Env,
  t : MlType,
) -> MlType raise {
  type_expunge(r => mlt_env(table, env, r), t)
}

///|
/// Extraction's [type_expunge_from_sign table env]:
/// [Mlutil.type_expunge_from_sign (mlt_env table env)].
fn extraction_type_expunge_from_sign(
  table : State,
  env : @kernel.Env,
  s : Signature,
  t : MlType,
) -> MlType raise {
  type_expunge_from_sign(r => mlt_env(table, env, r), s, t)
}

// Helpers (not upstream).

///|
/// [try f () with SingletonInductiveBecomesProp ind ->
/// error_singleton_become_prop ind], looking through located errors.
fn[T] extr_singleton_handler(f : () -> T raise) -> T raise {
  f() catch {
    e =>
      match @lib.Loc::strip(e) {
        @pretyping.SingletonInductiveBecomesProp(ind) =>
          error_singleton_become_prop(ind)
        _ => raise e
      }
  }
}

///|
/// [iterate f n x]: [f] applied [n] times to [x].
fn[A] extr_iterate(f : (A) -> A, n : Int, x : A) -> A {
  let mut x = x
  for _ in 0..<n {
    x = f(x)
  }
  x
}

///|
/// [List.interval n m]: [n; n+1; ...; m].
fn extr_interval(n : Int, m : Int) -> @list.List[Int] {
  let mut l = @list.List([])
  let mut i = m
  while i >= n {
    l = l.prepend(i)
    i = i - 1
  }
  l
}

///|
/// [List.combine l1 l2]
fn[A, B] extr_combine(
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[(A, B)] raise {
  if l1.length() != l2.length() {
    raise @clib.InvalidArgument("List.combine")
  }
  l1.zip(l2)
}

///|
/// [List.hd l]
fn[A] extr_hd(l : @list.List[A]) -> A raise {
  match l {
    More(x, ..) => x
    Empty => raise Failure("hd")
  }
}

///|
/// [List.chop n l]
fn[A] extr_chop(
  n : Int,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise {
  if n < 0 || n > l.length() {
    raise Failure("List.chop")
  }
  (l.take(n), l.drop(n))
}

///|
/// [List.firstn n l]
fn[A] extr_firstn(n : Int, l : @list.List[A]) -> @list.List[A] raise {
  if n < 0 || n > l.length() {
    raise Failure("firstn")
  }
  l.take(n)
}

///|
/// [List.skipn n l]
fn[A] extr_skipn(n : Int, l : @list.List[A]) -> @list.List[A] raise {
  if n < 0 || n > l.length() {
    raise Failure("List.skipn")
  }
  l.drop(n)
}

///|
/// [List.lastn n l]
fn[A] extr_lastn(n : Int, l : @list.List[A]) -> @list.List[A] raise {
  let len = l.length()
  if len < n {
    raise Failure("lastn")
  }
  l.drop(len - n)
}
