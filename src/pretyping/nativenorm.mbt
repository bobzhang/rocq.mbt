// Port of pretyping/nativenorm.ml: normalization by evaluation with the
// native compiler (src/nativecomp, WebAssembly).
//
// Differences with the OCaml implementation:
// * Values live in the WebAssembly engine; they are read back through the
//   handles of [@nativecomp.NQuery] (Nativevalues), released at the end of
//   [native_norm].
// * No profiler ("NativeCompute Profiling" and "NativeCompute Profile
//   Filename" are declared but profiling is reported as not supported on
//   the platform, as upstream does on platforms other than Linux).
// * Timings use the wall clock in milliseconds (@env.now).

///|
priv suberror NNFindAt {
  NNNotFound
}

///|
fn nativenorm_option_bool(key : Array[String]) -> @library.Getter[Bool] {
  @library.declare_bool_option_and_ref(key~, value=false) catch {
    e =>
      abort(
        "Nativenorm: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
let nativenorm_timing : @library.Getter[Bool] = nativenorm_option_bool([
  "NativeCompute", "Timing",
])

///|
let nativenorm_profiling : @library.Getter[Bool] = nativenorm_option_bool([
  "NativeCompute", "Profiling",
])

///|
let nativenorm_profile_filename : @library.Getter[String] = @library.declare_string_option_and_ref(
  key=["NativeCompute", "Profile", "Filename"],
  value="native_compute_profile.data",
) catch {
  e =>
    abort(
      "Nativenorm: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
fn nativenorm_anomaly(s : String) -> Error {
  @lib.Anomaly(None, None, @lib.strbrk(s))
}

///|
fn nn_invert_tag(
  cst : Bool,
  tag : Int32,
  reloc_tbl : Array[(Int32, Int32)],
) -> Int32 raise {
  for j in 0..<reloc_tbl.length() {
    let (tagj, arity) = reloc_tbl[j]
    if tag == tagj && ((cst && arity == 0) || !(cst || arity == 0)) {
      return j + 1
    }
  }
  raise NNNotFound
}

///|
fn nn_decompose_prod(
  env : @kernel.Env,
  t : @kernel.Constr,
) -> (@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr) raise {
  match env.whd_all(t) {
    Prod(name, dom, codom) => {
      let name = match name.name {
        Anonymous => { ..name, name: Name("x"), }
        _ => name
      }
      (name, dom, codom)
    }
    _ =>
      raise nativenorm_anomaly(
        "Returned a functional value in a type not recognized as a product type.",
      )
  }
}

///|
fn nn_app_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Constr, Array[@kernel.Constr]) {
  let t = clos_whd_flags(@kernel.red_all, env, sigma, c)
  @kernel.decompose_app(t)
}

///|
fn nn_find_rectype_a(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), Array[@kernel.Constr]) raise {
  let (t, l) = nn_app_type(env, sigma, c)
  match t {
    Ind(ind, u) => ((ind, u), l)
    _ => raise NNNotFound
  }
}

///|
fn reloc_tbl(mip : @kernel.OneInductiveBody) -> Array[(Int32, Int32)] {
  @kernel.mind_reloc_tbl(mip)
}

///|
fn construct_of_constr(
  cst : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tag : Int32,
  typ : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr) raise {
  let typ = clos_whd_flags(@kernel.red_all, env, sigma, typ)
  let (t, l) = @engine.decompose_app_e(sigma, typ)
  match t {
    Ind(ind, u) => {
      let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
      let nparams = mib.mind_nparams
      let params = l[0:nparams].to_owned()
      let i = nn_invert_tag(cst, tag, reloc_tbl(mip))
      let ctyp = instantiate_constructor_params(
        { ind, idx: i, },
        u,
        (mib, mip),
        @list.List::from_array(params),
      )
      (@kernel.mk_app(Construct({ ind, idx: i, }, u), params), ctyp)
    }
    _ => {
      guard @kernel.eq_constr(t, @kernel.type_of_int(env)) else { panic() }
      (Int(tag.to_int64()), t)
    }
  }
}

///|
fn nn_construct_of_constr_const(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tag : Int32,
  typ : @kernel.Constr,
) -> @kernel.Constr raise {
  construct_of_constr(true, env, sigma, tag, typ).0
}

///|
fn nn_get_case_annot(
  decls : @list.List[@kernel.RelDecl],
) -> Array[@kernel.BinderAnnot] {
  decls.rev().map(d => d.annot()).to_array()
}

///|
priv struct BranchType {
  decl : @list.List[(@kernel.BinderAnnot, @kernel.Constr)]
  nas : Array[@kernel.BinderAnnot]
  lft : @kernel.Lift
  codom : @kernel.Constr
}

///|
fn nn_build_branches_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mib : @kernel.MutualInductiveBody,
  mip : @kernel.OneInductiveBody,
  ind : @kernel.Inductive,
  u : @kernel.Instance,
  params : Array[@kernel.Constr],
  pctx : @kernel.RelContext,
  p : @kernel.Constr,
) -> Array[BranchType] raise {
  let rtbl = reloc_tbl(mip)
  let paramsl = @list.List::from_array(params)
  let p = @kernel.it_mk_lambda_or_letin(p, pctx)
  let build_one_branch = (i : Int32, ctx : @kernel.RelContext) => {
    let typi = instantiate_constructor_params(
      { ind, idx: i + 1, },
      u,
      (mib, mip),
      paramsl,
    )
    let (decl, indapp) = whd_decompose_prod(env, sigma, typi)
    let ((ind1, u1), cargs) = nn_find_rectype_a(env, sigma, indapp)
    let nparams = params.length()
    let carity = rtbl[i].1
    let crealargs = cargs[nparams:].to_owned()
    let codom = {
      let ndecl = decl.length()
      let papp = @kernel.mk_app(@kernel.lift(ndecl, p), crealargs)
      let cstr : @kernel.Constructor = { ind: ind1, idx: i + 1, }
      let relargs = Array::makei(carity, k => @kernel.Constr::Rel(carity - k))
      let params = params.map(c => @kernel.lift(ndecl, c))
      let dep_cstr = @kernel.mk_app(
        @kernel.mk_app(Construct(cstr, u1), params),
        relargs,
      )
      @kernel.mk_app(papp, [dep_cstr])
    }
    let decl_with_letin = ctx.decls.take(mip.mind_consnrealdecls[i])
    let nas = nn_get_case_annot(decl_with_letin).map(na => {
      ..na,
      relevance: @kernel.subst_instance_relevance(u, na.relevance),
    })
    fn get_lift(decls : @list.List[@kernel.RelDecl]) -> @kernel.Lift {
      match decls {
        Empty => @kernel.el_id
        More(LocalDef(_), tail=decls) =>
          @kernel.el_shft(1, @kernel.el_lift(get_lift(decls)))
        More(LocalAssum(_), tail=decls) => @kernel.el_lift(get_lift(decls))
      }
    }

    { decl, nas, lft: get_lift(decl_with_letin), codom, }
  }
  let res = []
  for i, lc in mip.mind_nf_lc {
    res.push(build_one_branch(i, lc.0))
  }
  res
}

///|
fn nn_build_case_type(
  pctx : @kernel.RelContext,
  p : @kernel.Constr,
  realargs : Array[@kernel.Constr],
  c : @kernel.Constr,
) -> @kernel.Constr {
  let p = @kernel.it_mk_lambda_or_letin(p, pctx)
  @kernel.mk_app(@kernel.mk_app(p, realargs), [c])
}

///|
/// The readback of values computed by the native compiler.
priv struct NNorm {
  q : @nativecomp.NQuery
  sigma : @engine.EvarMap
}

///|
fn NNorm::branch_of_switch(
  self : NNorm,
  lvl : Int32,
  ans : @nativecomp.AnnotSw,
  bs : @nativecomp.NVal,
) -> Array[@nativecomp.NVal] raise {
  let q = self.q
  ans.asw_reloc.map(ta => {
    let (tag, arity) = ta
    let ci = if arity == 0 {
      q.mk_const(tag)
    } else {
      q.mk_block(tag, q.mk_rels_accu(lvl, arity))
    }
    q.apply(bs, ci)
  })
}

///|
fn nn_get_proj(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  proj_arg : Int32,
) -> (@kernel.Projection, @kernel.Relevance) {
  let (p, r) = env.get_projection(ind, proj_arg~)
  ({ repr: p, unfolded: true, }, r)
}

///|
fn NNorm::nf_val(
  self : NNorm,
  env : @kernel.Env,
  v : @nativecomp.NVal,
  typ : @kernel.Constr,
) -> @kernel.Constr raise {
  let q = self.q
  match q.kind_of_value(v) {
    Vaccu(accu) => self.nf_accu(env, accu)
    Vprod(na, dom, codom) => self.nf_prod(env, na, dom, codom).0
    Vfun(f) => {
      let lvl = env.nb_rel()
      let (name, dom, codom) = nn_decompose_prod(env, typ)
      let env = env.push_rel(LocalAssum(name, dom))
      let body = self.nf_val(env, q.apply(f, q.mk_rel_accu(lvl)), codom)
      Lambda(name, dom, body)
    }
    Vconst(n) => nn_construct_of_constr_const(env, self.sigma, n, typ)
    Vint64(i) => Int(i)
    Vfloat64(f) => Float(f)
    Vstring(s) => String(s)
    Varray(t) => self.nf_array(env, t, typ)
    Vblock(_) => self.nf_blocks(env, v, typ)
  }
}

///|
/// The [Vblock] case of [nf_val] (deviation: a loop, as [nf_blocks] in
/// vnorm.mbt). The last field of a constructor block (the tail [n] of
/// [S n], [l] of [cons x l]) is read by this loop when it is itself a
/// block, instead of a recursive [nf_val] as deep as the value, which
/// overflows the small stack of a browser's worker. The fields are read in
/// the same order and with the same types as [nf_bargs].
fn NNorm::nf_blocks(
  self : NNorm,
  env : @kernel.Env,
  v : @nativecomp.NVal,
  typ : @kernel.Constr,
) -> @kernel.Constr raise {
  let q = self.q
  let spine : Array[(@kernel.Constr, Array[@kernel.Constr])] = []
  let mut v = v
  let mut typ = typ
  let mut c : @kernel.Constr? = None
  while c is None {
    guard q.kind_of_value(v) is Vblock(b) else {
      c = Some(self.nf_val(env, v, typ))
      break
    }
    let (capp, ctyp) = construct_of_constr(
      false,
      env,
      self.sigma,
      q.block_tag(b),
      typ,
    )
    let len = q.block_size(b)
    let mut t = ctyp
    let args = []
    for i in 0..<(len - 1) {
      let (_, dom, codom) = nn_decompose_prod(env, t)
      let a = self.nf_val(env, q.block_field(b, i), dom)
      t = @kernel.subst1(a, codom)
      args.push(a)
    }
    if len == 0 {
      c = Some(@kernel.mk_app(capp, args))
    } else {
      let (_, dom, _) = nn_decompose_prod(env, t)
      spine.push((capp, args))
      v = q.block_field(b, len - 1)
      typ = dom
    }
  }
  let mut c = c.unwrap()
  while spine.pop() is Some((capp, args)) {
    args.push(c)
    c = @kernel.mk_app(capp, args)
  }
  c
}

///|
fn NNorm::nf_type(
  self : NNorm,
  env : @kernel.Env,
  v : @nativecomp.NVal,
) -> @kernel.Constr raise {
  match self.q.kind_of_value(v) {
    Vaccu(accu) => self.nf_accu(env, accu)
    Vprod(na, dom, codom) => self.nf_prod(env, na, dom, codom).0
    _ => raise nativenorm_anomaly("Nativenorm.nf_type")
  }
}

///|
fn NNorm::nf_type_sort(
  self : NNorm,
  env : @kernel.Env,
  v : @nativecomp.NVal,
) -> (@kernel.Constr, @kernel.Sort) raise {
  match self.q.kind_of_value(v) {
    Vaccu(accu) => {
      let (t, s) = self.nf_accu_type(env, accu)
      match env.whd_all(s) {
        Sort(s) => (t, s)
        _ => raise nativenorm_anomaly("Value should be a sort")
      }
    }
    Vprod(na, dom, codom) => self.nf_prod(env, na, dom, codom)
    _ => raise nativenorm_anomaly("Nativenorm.nf_type_sort")
  }
}

///|
fn NNorm::nf_accu(
  self : NNorm,
  env : @kernel.Env,
  accu : @nativecomp.NVal,
) -> @kernel.Constr raise {
  let q = self.q
  let atom = q.atom_of_accu(accu)
  if q.accu_nargs(accu) == 0 {
    self.nf_atom(env, atom)
  } else {
    let (a, typ) = self.nf_atom_type(env, atom)
    let (_, args) = self.nf_args(env, q.accu_args(accu), typ)
    @kernel.mk_app(a, args)
  }
}

///|
fn NNorm::nf_accu_type(
  self : NNorm,
  env : @kernel.Env,
  accu : @nativecomp.NVal,
) -> (@kernel.Constr, @kernel.Constr) raise {
  let q = self.q
  let atom = q.atom_of_accu(accu)
  if q.accu_nargs(accu) == 0 {
    self.nf_atom_type(env, atom)
  } else {
    let (a, typ) = self.nf_atom_type(env, atom)
    let (t, args) = self.nf_args(env, q.accu_args(accu), typ)
    (@kernel.mk_app(a, args), t)
  }
}

///|
/// [nf_args]: the arguments are in application order (upstream takes them
/// reversed and folds right).
fn NNorm::nf_args(
  self : NNorm,
  env : @kernel.Env,
  args : Array[@nativecomp.NVal],
  t : @kernel.Constr,
) -> (@kernel.Constr, Array[@kernel.Constr]) raise {
  let mut t = t
  let l = []
  for arg in args {
    let (_, dom, codom) = nn_decompose_prod(env, t)
    let c = self.nf_val(env, arg, dom)
    t = @kernel.subst1(c, codom)
    l.push(c)
  }
  (t, l)
}

///|
fn NNorm::nf_prod(
  self : NNorm,
  env : @kernel.Env,
  na : @kernel.Name,
  dom : @nativecomp.NVal,
  codom : @nativecomp.NVal,
) -> (@kernel.Constr, @kernel.Sort) raise {
  let q = self.q
  let (dom, sdom) = self.nf_type_sort(env, dom)
  let rdom = sdom.relevance()
  let na : @kernel.BinderAnnot = { name: na, relevance: rdom, }
  let vn = q.mk_rel_accu(env.nb_rel())
  let env = env.push_rel(LocalAssum(na, dom))
  let (codom, scodom) = self.nf_type_sort(env, q.apply(codom, vn))
  (Prod(na, dom, codom), @kernel.sort_of_product(env, sdom, scodom))
}

///|
fn NNorm::nf_atom(
  self : NNorm,
  env : @kernel.Env,
  atom : @nativecomp.Atom,
) -> @kernel.Constr raise {
  match atom {
    Arel(i) => Rel(env.nb_rel() - i)
    Aconstant(c, u) => Const(c, u)
    Aind(ind, u) => Ind(ind, u)
    Asort(s) => Sort(s)
    Avar(id) => Var(id)
    Aproj(ind, k, c) => {
      let (c, cty) = self.nf_accu_type(env, c)
      let (p, r) = nn_get_proj(env, ind, k)
      let ((_, u), _) = nn_find_rectype_a(env, self.sigma, cty)
      let r = @kernel.subst_instance_relevance(u, r)
      Proj(p, r, c)
    }
    _ => self.nf_atom_type(env, atom).0
  }
}

///|
fn NNorm::nf_atom_type(
  self : NNorm,
  env : @kernel.Env,
  atom : @nativecomp.Atom,
) -> (@kernel.Constr, @kernel.Constr) raise {
  let q = self.q
  let sigma = self.sigma
  match atom {
    Arel(i) => {
      let n = env.nb_rel() - i
      (Rel(n), @kernel.type_of_relative(env, n))
    }
    Aconstant(c, u) => (Const(c, u), @kernel.type_of_constant_in(env, c, u))
    Aind(ind, u) => (Ind(ind, u), type_of_inductive(env, ind, u))
    Asort(s) => (Sort(s), @kernel.type_of_sort(s))
    Avar(id) => (Var(id), @kernel.type_of_variable(env, id))
    Acase(ans, accu, p, bs) => {
      let (a, ta) = self.nf_accu_type(env, accu)
      let ((ind, u), allargs) = nn_find_rectype_a(env, sigma, ta)
      let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
      let nparams = mib.mind_nparams
      let params = allargs[0:nparams].to_owned()
      let realargs = allargs[nparams:].to_owned()
      let pctx = {
        let realdecls = mip.mind_arity_ctxt.decls.take(mip.mind_nrealdecls)
        // NB expand_arity doesn't look at the relevances in nas
        let nas = realdecls.rev().map(d => d.annot()).to_array()
        nas.push({ name: Name("c"), relevance: Relevant, })
        @kernel.expand_arity(mib, mip, ind, u, params, nas)
      }
      let (p, relevance) = self.nf_predicate(env, p, pctx)
      // the types of the branches
      let btypes = nn_build_branches_type(
        env, sigma, mib, mip, ind, u, params, pctx, p,
      )
      // the branches
      let bsw = self.branch_of_switch(env.nb_rel(), ans, bs)
      let branches = []
      for i, v in bsw {
        let bt = btypes[i]
        let b = self.nf_val(@engine.push_rels_assum(bt.decl, env), v, bt.codom)
        branches.push(
          (
            { names: bt.nas, body: @kernel.exliftn(bt.lft, b), } :
            @kernel.CaseBranch),
        )
      }
      let tcase = nn_build_case_type(pctx, p, realargs, a)
      let ret : @kernel.CaseReturn = {
        names: nn_get_case_annot(pctx.decls),
        body: p,
        relevance,
      }
      let ci = make_case_info(env, ind, MatchStyle)
      let iv : @kernel.CaseInvert = if internal_should_invert_case(
          env, sigma, relevance, ci,
        ) {
        CaseInvert(realargs)
      } else {
        NoInvert
      }
      (Case(ci, u, params, ret, iv, a, branches), tcase)
    }
    Afix(tt, ft, rp, s) => {
      let tts = tt.map(t => self.nf_type_sort(env, t))
      let tt = tts.map(x => x.0)
      let names = tts.map(x => {
        (
          { name: Name("Ffix"), relevance: x.1.relevance(), } :
          @kernel.BinderAnnot)
      })
      let lvl = env.nb_rel()
      let nbfix = ft.length()
      let fargs = q.mk_rels_accu(lvl, nbfix)
      // the bodies are ignored by push_rec_types
      let env = env.push_rec_types({ names, types: tt, bodies: [], })
      // the types of the arguments (in tt) are evaluated in an environment
      // where the fixpoints have been pushed
      let bodies = []
      for i, v in ft {
        bodies.push(
          self.nf_val(env, q.napply(v, fargs), @kernel.lift(nbfix, tt[i])),
        )
      }
      (
        Fix({ recindxs: rp, index: s, decl: { names, types: tt, bodies, }, }),
        tt[s],
      )
    }
    Acofix(tt, ft, s, args) => {
      let tts = tt.map(t => self.nf_type_sort(env, t))
      let tt = tts.map(x => x.0)
      let names = tts.map(x => {
        (
          { name: Name("Fcofix"), relevance: x.1.relevance(), } :
          @kernel.BinderAnnot)
      })
      let lvl = env.nb_rel()
      let fargs = q.mk_rels_accu(lvl, ft.length())
      let (ty, args) = self.nf_args(env, args, tt[s])
      let env = env.push_rec_types({ names, types: tt, bodies: [], })
      let nbfix = ft.length()
      let bodies = []
      for i, v in ft {
        // Deviation (upstream bug): as for [Afix], the types are lifted over
        // the cofixpoints pushed in [env]
        bodies.push(
          self.nf_val(env, q.napply(v, fargs), @kernel.lift(nbfix, tt[i])),
        )
      }
      // Deviation (upstream bug): the type of the applied cofixpoint, not
      // [tt.(s)]
      (
        @kernel.mk_app(
          CoFix({ index: s, decl: { names, types: tt, bodies, }, }),
          args,
        ),
        ty,
      )
    }
    Aevar(evk, args) => self.nf_evar(env, evk, args)
    Aproj(ind, k, c) => {
      let (c, tc) = self.nf_accu_type(env, c)
      let (p, _) = nn_get_proj(env, ind, k)
      let (r, ty) = @kernel.type_of_projection(env, p, c, tc)
      (Proj(p, r, c), ty)
    }
  }
}

///|
fn NNorm::nf_predicate(
  self : NNorm,
  env : @kernel.Env,
  v : @nativecomp.NVal,
  pctx : @kernel.RelContext,
) -> (@kernel.Constr, @kernel.Relevance) raise {
  let q = self.q
  // fold_right over the context (most recent first): oldest first
  let decls = pctx.decls.rev()
  let mut k = env.nb_rel()
  let mut v = v
  for decl in decls {
    match decl {
      LocalDef(_) => k += 1
      LocalAssum(_) =>
        match q.kind_of_value(v) {
          Vfun(f) => {
            v = q.apply(f, q.mk_rel_accu(k))
            k += 1
          }
          _ => raise nativenorm_anomaly("Nativenorm.nf_predicate")
        }
    }
  }
  let env = env.push_rel_context(pctx)
  let body = self.nf_type(env, v)
  let rel = relevance_of_type(env, self.sigma, body)
  (body, rel)
}

///|
fn NNorm::nf_evar(
  self : NNorm,
  env : @kernel.Env,
  evk : Int32,
  args : Array[@nativecomp.NVal],
) -> (@kernel.Constr, @kernel.Constr) raise {
  let sigma = self.sigma
  let evi = sigma.find_undefined(evk) catch {
    _ => raise nativenorm_anomaly("Nativenorm.nf_evar")
  }
  let hyps = @engine.evar_filtered_hyps(evi).env_named_ctx
  if hyps.is_empty() {
    guard args.is_empty() else {
      raise nativenorm_anomaly("Nativenorm.nf_evar")
    }
    let ty = @engine.to_constr(
      abort_on_undefined_evars=false,
      sigma,
      @engine.evar_concl(evi),
    )
    (Evar(evk, @clib.SList::empty()), ty)
  } else {
    // Let-bound arguments are present in the evar arguments but not in the
    // type, so we turn the let into a product.
    let ty = @engine.evar_concl(evi)
    let t = hyps.fold(init=ty, (acc, d) => {
      let d : @kernel.NamedDecl = match d {
        NLocalDef(id, r, _, ty) => NLocalAssum(id, r, ty)
        d => d
      }
      @engine.mk_named_prod_or_letin(sigma, d, acc)
    })
    let t = @engine.to_constr(abort_on_undefined_evars=false, sigma, t)
    // the arguments of the evar are in the order of the named context
    // (most recent first): the product is in the other order
    let rargs = args.rev()
    let (ty, cargs) = self.nf_args(env, rargs, t)
    (@engine.mk_levar(sigma, evk, cargs.rev()), ty)
  }
}

///|
fn NNorm::nf_array(
  self : NNorm,
  env : @kernel.Env,
  t : @nativecomp.NVal,
  typ : @kernel.Constr,
) -> @kernel.Constr raise {
  let q = self.q
  let (ty, allargs) = nn_app_type(env, self.sigma, typ)
  let typ_elem = allargs[0]
  let vdef = q.parray_default(t)
  let len = q.parray_length(t)
  let elems = []
  for i in 0..<len {
    elems.push(self.nf_val(env, q.parray_get(t, i), typ_elem))
  }
  let u = match ty {
    Const(_, u) => u
    _ => raise nativenorm_anomaly("Nativenorm.nf_array")
  }
  Array(u, elems, self.nf_val(env, vdef, typ_elem), typ_elem)
}

///|
fn nn_time() -> Double {
  @env.now().to_double() / 1000.0
}

///|
fn nn_timing(
  print_timing : Bool,
  what : String,
  t0 : Double,
  t1 : Double,
) -> Unit {
  if print_timing {
    let d = t1 - t0
    let ms = (d * 100000.0).round() / 100000.0
    @lib.Feedback::msg_info(@lib.str("native_compute: \{what} done in \{ms}"))
  }
}

///|
/// Whether this program has a WebAssembly engine for the native compiler;
/// without one, [native_compute] computes as [vm_compute] (redexpr.mbt).
pub fn native_compute_available() -> Bool {
  @nativecomp.runner_available()
}

///|
fn native_norm_aux(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  ty : @kernel.Constr,
) -> @kernel.Constr raise {
  let print_timing = (nativenorm_timing.get)()
  if (nativenorm_profiling.get)() {
    ignore((nativenorm_profile_filename.get)())
    @lib.Feedback::msg_info(
      @lib.str(
        "Native_compute profiling not supported on the platform: WebAssembly",
      ),
    )
  }
  let prefix = @nativecomp.get_prefix()
  let evars : @kernel.GenlambdaEvars = { evars_val: sigma.evar_handler(), }
  let tnc0 = nn_time()
  let (code, symbols, upds) = @nativecomp.mk_norm_code(env, evars, prefix, c)
  let tnc1 = nn_time()
  nn_timing(print_timing, "Conversion to native code", tnc0, tnc1)
  let tc0 = nn_time()
  let bytes = @nativecomp.compile(code, symbols)
  let tc1 = nn_time()
  nn_timing(print_timing, "Compilation", tc0, tc1)
  let t0 = nn_time()
  let inst = @nativecomp.execute_library(prefix, bytes, symbols, upds)
  let q = @nativecomp.NQuery::new(inst)
  let mark = q.mark()
  let t1 = nn_time()
  nn_timing(print_timing, "Evaluation", t0, t1)
  let res = { q, sigma, }.nf_val(env, q.result(0), ty) catch {
    e => {
      q.release(mark) catch {
        _ => ()
      }
      raise e
    }
  }
  q.release(mark)
  let t2 = nn_time()
  nn_timing(print_timing, "Reification", t1, t2)
  res
}

///|
/// [Nativenorm.native_norm]
pub fn native_norm(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  ty : @kernel.Constr,
) -> @kernel.Constr raise {
  if !env.typing_flags().enable_native_compiler {
    raise @lib.UserError(
      None,
      @lib.str("Native_compute reduction has been disabled."),
    )
  }
  native_norm_aux(env, sigma, c, ty) catch {
    @nativecomp.NativeError(_) as e if e.is_stack_overflow() => {
      // not upstream: redo the computation with the VM (see
      // [@nativecomp.warn_stack_overflow])
      @nativecomp.warn_stack_overflow.warn(())
      cbv_vm(env, sigma, c, ty)
    }
    @nativecomp.NativeError(s) => raise @lib.UserError(None, @lib.str(s))
    e => raise e
  }
}
