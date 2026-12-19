// Port of plugins/extraction/extract_env.ml (+ extract_env.mli), first
// part: computing the Rocq environment (Part I: the visit of the needed
// dependencies, the extraction of structures, modules and signatures,
// [mono_environment]). The input/output primitives and the extraction
// commands (Parts II and III) are in extract_env_part2.mbt.
//
// Deviations:
// - Names (see the naming convention in miniml.mbt). The module [Visit]
//   is the private struct [XenvVisit] with methods ([Visit.make] is
//   [XenvVisit::make], ...); its [KNset] is a sorted set of the private
//   [XenvKn] (a [KerName.t * InfvInst.t] whose [Compare] is upstream's
//   [KNOrd.compare]). The local [exception Impossible] is the private
//   suberror [XenvImpossible] (Mlutil's [Impossible] is another
//   exception, as upstream).
// - Structures: the [structure_body]s of the module signatures are arrays
//   here, the structures of [extract_structure] / [extract_structure_spec]
//   are lists ([@list.List]) as upstream, converted at the boundaries;
//   [Environ.Internal.overwrite_structure] is
//   [@kernel.Env::overwrite_structure] (it takes the array).
// - The callbacks of Modutil's [*_iter_references] cannot raise
//   ([DoRef]): [Visit.add_decl_deps] / [add_spec_deps] and the
//   [type_iter_references] of [extract_mexpr_spec] collect the references
//   in iteration order, then add them one by one (the iteration itself is
//   pure, so the effects and the first error raised are upstream's).
// - [Mod_typing.translate_module] / [translate_modtype] take no VM handler
//   here (the VM code of constants is compiled on demand): [vm_state] is not needed.
// - [assert false] aborts; [List.hd]'s [Failure "hd"] and [List.chop]'s
//   [Failure "List.chop"] are [Failure]s with these messages.

///|
/// [toplevel_env ()]
fn toplevel_env() -> (
  @kernel.ModPath,
  @list.List[(String, @kernel.StructureFieldBody)],
) raise {
  let (mp, struc) = @kernel.flatten_env(@library.Global::safe_env())
  (mp, struc.rev())
}

///|
/// [environment_until dir_opt]
fn environment_until(
  dir_opt : @kernel.DirPath?,
) -> @list.List[
  (@kernel.ModPath, @list.List[(String, @kernel.StructureFieldBody)]),
] raise {
  fn parse(
    l : @list.List[@kernel.DirPath],
  ) -> @list.List[
    (@kernel.ModPath, @list.List[(String, @kernel.StructureFieldBody)]),
  ] raise {
    match l {
      Empty =>
        if dir_opt is None {
          @list.List([toplevel_env()])
        } else {
          @list.List([])
        }
      More(d, tail=l) => {
        let mp : @kernel.ModPath = MPfile(d)
        let meb = @kernel.destr_nofunctor(
          mp,
          @kernel.mod_type(@library.Global::lookup_module(mp)),
        )
        let meb = @list.List(meb)
        match dir_opt {
          Some(d1) if d == d1 => @list.List([(mp, meb)])
          _ => parse(l).prepend((mp, meb))
        }
      }
    }
  }

  parse(@vernac.Library::loaded_libraries())
}

// Visit: a structure recording the needed dependencies for the current
// extraction

///|
/// An element of [Visit.KNset]: [KerName.t * InfvInst.t].
priv struct XenvKn {
  kn : @kernel.KerName
  inst : InfvInst
}

///|
impl Eq for XenvKn with fn equal(a, b) {
  a.kn == b.kn && a.inst.equal(b.inst)
}

///|
/// [KNOrd.compare]
impl Compare for XenvKn with fn compare(a, b) {
  let c = Compare::compare(a.kn, b.kn)
  if c == 0 {
    a.inst.compare(b.inst)
  } else {
    c
  }
}

///|
/// [Visit.t]: the imperative internal visit lists.
priv struct XenvVisit {
  mut kn : @sorted_set.SortedSet[XenvKn]
  mut mp : @sorted_set.SortedSet[@kernel.ModPath]
  mut mp_all : @sorted_set.SortedSet[@kernel.ModPath]
}

///|
/// [Visit.make ()]
fn XenvVisit::make() -> XenvVisit {
  {
    kn: @sorted_set.SortedSet::empty(),
    mp: @sorted_set.SortedSet::empty(),
    mp_all: @sorted_set.SortedSet::empty(),
  }
}

///|
/// [Visit.needed_ind v i inst]
fn XenvVisit::needed_ind(
  self : XenvVisit,
  i : @kernel.MutInd,
  inst : InfvInst,
) -> Bool {
  self.kn.contains({ kn: i.user, inst, })
}

///|
/// [Visit.needed_cst v c inst]
fn XenvVisit::needed_cst(
  self : XenvVisit,
  c : @kernel.Constant,
  inst : InfvInst,
) -> Bool {
  self.kn.contains({ kn: c.user, inst, })
}

///|
/// [Visit.needed_mp v mp]
fn XenvVisit::needed_mp(self : XenvVisit, mp : @kernel.ModPath) -> Bool {
  self.mp.contains(mp) || self.mp_all.contains(mp)
}

///|
/// [Visit.needed_mp_all v mp]
fn XenvVisit::needed_mp_all(self : XenvVisit, mp : @kernel.ModPath) -> Bool {
  self.mp_all.contains(mp)
}

///|
/// [Visit.add_mp v mp]
fn XenvVisit::add_mp(self : XenvVisit, mp : @kernel.ModPath) -> Unit raise {
  check_loaded_modfile(mp)
  self.mp = prefixes_mp(mp).union(self.mp)
}

///|
/// [Visit.add_mp_all v mp]: add the module path and all its prefixes to
/// the mp visit list. We'll keep all fields of these modules.
fn XenvVisit::add_mp_all(self : XenvVisit, mp : @kernel.ModPath) -> Unit raise {
  check_loaded_modfile(mp)
  self.mp = prefixes_mp(mp).union(self.mp)
  self.mp_all = self.mp_all.insert(mp)
}

///|
/// [Visit.add_kn v kn inst]
fn XenvVisit::add_kn(
  self : XenvVisit,
  kn : @kernel.KerName,
  inst : InfvInst,
) -> Unit raise {
  self.kn = self.kn.insert({ kn, inst, })
  self.add_mp(kn.modpath)
}

///|
/// [Visit.add_ref v r]
fn XenvVisit::add_ref(self : XenvVisit, r : Global) -> Unit raise {
  match r.glob {
    ConstRef(c) => self.add_kn(c.user, r.inst)
    IndRef(ind) => self.add_kn(ind.mind.user, r.inst)
    ConstructRef(cstr) => self.add_kn(cstr.ind.mind.user, r.inst)
    VarRef(_) => abort("Extract_env.Visit.add_ref: assert false")
  }
}

///|
/// Add the references collected by an iteration (see the header).
fn XenvVisit::add_refs(self : XenvVisit, refs : Array[Global]) -> Unit raise {
  for r in refs {
    self.add_ref(r)
  }
}

///|
/// [Visit.add_decl_deps v decl]
fn XenvVisit::add_decl_deps(self : XenvVisit, decl : MlDecl) -> Unit raise {
  let refs = []
  decl_iter_references(
    r => refs.push(r),
    r => refs.push(r),
    r => refs.push(r),
    decl,
  )
  self.add_refs(refs)
}

///|
/// [Visit.add_spec_deps v spec]
fn XenvVisit::add_spec_deps(self : XenvVisit, spec : MlSpec) -> Unit raise {
  let refs = []
  spec_iter_references(
    r => refs.push(r),
    r => refs.push(r),
    r => refs.push(r),
    spec,
  )
  self.add_refs(refs)
}

///|
/// [get_mono_inst_univs]
fn get_mono_inst_univs(u : @kernel.Universes) -> @list.List[InfvInst] {
  match u {
    Monomorphic => @list.List([InfvInst::empty()])
    Polymorphic(uctx) => InfvInst::generate(uctx)
  }
}

///|
/// [get_mono_inst]
fn get_mono_inst(f : @kernel.StructureFieldBody) -> @list.List[InfvInst] {
  match f {
    SFBconst(cb) => get_mono_inst_univs(cb.const_universes)
    SFBmind(mib) => get_mono_inst_univs(mib.mind_universes)
    SFBrules(_) => @list.List([InfvInst::empty()])
    SFBmodule(_) | SFBmodtype(_) =>
      abort("Extract_env.get_mono_inst: assert false")
  }
}

///|
/// [add_field_label venv mp]
fn add_field_label(
  venv : XenvVisit,
  mp : @kernel.ModPath,
  field : (String, @kernel.StructureFieldBody),
) -> Unit raise {
  let (lab, f) = field
  match f {
    SFBconst(_) | SFBmind(_) | SFBrules(_) => {
      let insts = get_mono_inst(f)
      for inst in insts {
        venv.add_kn(@kernel.KerName::make(mp, lab), inst)
      }
    }
    SFBmodule(_) | SFBmodtype(_) => venv.add_mp_all(MPdot(mp, lab))
  }
}

///|
/// [add_labels venv mp]
fn add_labels(
  venv : XenvVisit,
  mp : @kernel.ModPath,
  sign : @kernel.ModuleSignature,
) -> Unit raise {
  match sign {
    MoreFunctor(_, _, m) => add_labels(venv, mp, m)
    NoFunctor(sign) =>
      for f in sign {
        add_field_label(venv, mp, f)
      }
  }
}

///|
/// [exception Impossible] (local to Extract_env)
priv suberror XenvImpossible

///|
/// [check_arity env cb]
fn check_arity(
  env : @kernel.Env,
  cb : @kernel.ConstantBody,
) -> Unit raise XenvImpossible {
  let t = cb.const_type
  if env.is_arity(t) {
    raise XenvImpossible
  }
}

///|
/// [get_body lbody]
fn get_body(lbody : @kernel.Constr) -> @kernel.Constr {
  @engine.of_constr(lbody)
}

///|
/// [check_fix env sg cb i]
fn check_fix(
  env : @kernel.Env,
  sg : @engine.EvarMap,
  cb : @kernel.ConstantBody,
  i : Int32,
) -> (Bool, @kernel.RecDecl) raise XenvImpossible {
  match cb.const_body {
    Def(lbody) =>
      match @engine.kind(sg, get_body(lbody)) {
        Fix(fix) if i == fix.index => {
          check_arity(env, cb)
          (true, fix.decl)
        }
        CoFix(cofix) if i == cofix.index => {
          check_arity(env, cb)
          (false, cofix.decl)
        }
        _ => raise XenvImpossible
      }
    Undef(_) | OpaqueDef(_) | Primitive(_) | Symbol(_) => raise XenvImpossible
  }
}

///|
/// [prec_declaration_equal sg (na1, ca1, ta1) (na2, ca2, ta2)]
fn prec_declaration_equal(
  sg : @engine.EvarMap,
  d1 : @kernel.RecDecl,
  d2 : @kernel.RecDecl,
) -> Bool {
  fn arr_equal(
    eq : (@kernel.Constr, @kernel.Constr) -> Bool,
    a1 : Array[@kernel.Constr],
    a2 : Array[@kernel.Constr],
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

  let na1 = d1.names
  let na2 = d2.names
  let names_equal = if na1.length() != na2.length() {
    false
  } else {
    let mut ok = true
    for i in 0..<na1.length() {
      if !(na1[i].name == na2[i].name &&
        @engine.ERelevance::equal(sg, na1[i].relevance, na2[i].relevance)) {
        ok = false
        break
      }
    }
    ok
  }
  names_equal &&
  arr_equal((a, b) => @engine.eq_constr_e(sg, a, b), d1.types, d2.types) &&
  arr_equal((a, b) => @engine.eq_constr_e(sg, a, b), d1.bodies, d2.bodies)
}

///|
/// [make_cst cb mp l]
fn make_cst(
  cb : @kernel.ConstantBody,
  mp : @kernel.ModPath,
  l : String,
) -> @kernel.Constant {
  @kernel.constant_of_decl(@kernel.KerName::make(mp, l), cb)
}

///|
/// [make_mind mib mp l]
fn make_mind(
  mib : @kernel.MutualInductiveBody,
  mp : @kernel.ModPath,
  l : String,
) -> @kernel.MutInd {
  @kernel.mind_of_decl(@kernel.KerName::make(mp, l), mib)
}

///|
/// [factor_fix env sg mp l cb msb]
fn factor_fix(
  env : @kernel.Env,
  sg : @engine.EvarMap,
  mp : @kernel.ModPath,
  l : String,
  cb : @kernel.ConstantBody,
  msb : @list.List[(String, @kernel.StructureFieldBody)],
) -> (
  Array[@kernel.Constant],
  @kernel.RecDecl,
  @list.List[(String, @kernel.StructureFieldBody)],
) raise {
  let check = check_fix(env, sg, cb, 0)
  let (_, recd) = check
  let n = recd.names.length()
  let l = make_cst(cb, mp, l)
  if n == 1 {
    ([l], recd, msb)
  } else {
    if msb.length() < n - 1 {
      raise XenvImpossible
    }
    let msb1 = msb.take(n - 1)
    let msb2 = msb.drop(n - 1)
    let labels = Array::make(n, l)
    for j, field in msb1 {
      match field {
        (l1, SFBconst(cb1)) => {
          let check1 = check_fix(env, sg, cb1, j + 1)
          if !(check.0 == check1.0 &&
            prec_declaration_equal(sg, check.1, check1.1)) {
            raise XenvImpossible
          }
          labels[j + 1] = make_cst(cb1, mp, l1)
        }
        _ => raise XenvImpossible
      }
    }
    (labels, recd, msb2)
  }
}

// Expanding a [module_alg_expr] into a version without abbreviations or
// functor applications. This is done via a detour to entries (hack
// proposed by Elie)

///|
/// Not in upstream: the languages whose expansion of functor applications
/// uses the implementation of the functors (see [implementation_env]).
let implementation_expansion_langs : Array[Lang] = []

///|
/// Not in upstream: in the languages that expand functor applications
/// (all but OCaml), use the implementation of a functor with an opaque
/// signature ([Module F (X : S) : T. ... End F]) instead of its signature
/// [T], whose constants have no body (they would be extracted as axioms).
/// Called by the MoonBit backend; OCaml (which keeps the applications),
/// Haskell, Scheme and JSON behave as upstream.
pub fn register_implementation_expansion(l : Lang) -> Unit {
  if !implementation_expansion_langs.contains(l) {
    implementation_expansion_langs.push(l)
  }
}

///|
/// Not in upstream: [env] where the functor at the head of the application
/// [me], if it has an opaque signature ([Struct] implementation), has its
/// implementation as signature. The functor is then applied as one with a
/// transparent signature ([Module F (X : S) <: T]), whose body is its
/// implementation.
fn implementation_env(
  env : @kernel.Env,
  me : @kernel.ModuleAlgExpr,
) -> @kernel.Env {
  match me {
    MEapply(f, _) => implementation_env(env, f)
    MEwith(_) => env
    MEident(mp) =>
      match env.lookup_module(mp) {
        Some(mb) =>
          match (@kernel.mod_type(mb), mb.mod_expr) {
            (MoreFunctor(_) as sign, ModBodyVal(Struct(reso, struc))) =>
              env.shallow_add_module(mp, {
                mod_expr: ModBodyVal(FullStruct),
                mod_type: @kernel.annotate_struct_body(struc, sign),
                mod_type_alg: None,
                mod_delta: reso,
              })
            _ => env
          }
        None => env
      }
  }
}

///|
/// [expand_mexpr env mp me]
fn expand_mexpr(
  env : @kernel.Env,
  mp : @kernel.ModPath,
  me : @kernel.ModuleAlgExpr,
) -> (@kernel.ModuleSignature, @kernel.DeltaResolver) raise {
  let env = if implementation_expansion_langs.contains(lang()) {
    implementation_env(env, me)
  } else {
    env
  }
  let inl = @vernac.default_inline_level()
  // hack: in order not to overwrite the module binding mp, we first give it a
  // name that should not be part of the env and then substitute it away
  let mp0 = @kernel.ModPath::dummy()
  let state = (
    (env.universes(), @sorted_set.SortedSet::empty()),
    @pretyping.inferred_universes,
  )
  let ((mb, _), _) = @kernel.translate_module(
    state,
    env,
    mp0,
    inl,
    MExpr([], me, None),
  )
  let sign = @kernel.mod_type(mb)
  let reso = @kernel.mod_delta(mb)
  @kernel.subst_modtype_signature_and_resolver(mp0, mp, sign, reso)
}

///|
/// [expand_modtype env mp me]
fn expand_modtype(
  env : @kernel.Env,
  mp : @kernel.ModPath,
  me : @kernel.ModuleAlgExpr,
) -> @kernel.GenericModuleBody raise {
  let inl = @vernac.default_inline_level()
  let state = (
    (env.universes(), @sorted_set.SortedSet::empty()),
    @pretyping.inferred_universes,
  )
  let (mtb, _cst) = @kernel.translate_modtype(state, env, mp, inl, ([], me))
  mtb
}

///|
/// [no_delta]
fn no_delta(mp : @kernel.ModPath) -> @kernel.DeltaResolver {
  @kernel.empty_delta_resolver(mp)
}

///|
/// [flatten_modtype env mp me_alg struc_opt]
fn flatten_modtype(
  env : @kernel.Env,
  mp : @kernel.ModPath,
  me_alg : @kernel.ModuleAlgExpr,
  struc_opt : @kernel.ModuleSignature?,
) -> (@kernel.ModuleSignature, @kernel.DeltaResolver) raise {
  match struc_opt {
    Some(me) => (me, no_delta(mp))
    None => {
      let mtb = expand_modtype(env, mp, me_alg)
      (@kernel.mod_type(mtb), @kernel.mod_delta(mtb))
    }
  }
}

///|
/// [env_for_mtb_with_def env mp me idl]: ad-hoc update of environment,
/// inspired by [Mod_typing.check_with_aux_def].
fn env_for_mtb_with_def(
  env : @kernel.Env,
  mp : @kernel.ModPath,
  me : @kernel.ModuleSignature,
  idl : Array[String],
) -> @kernel.Env raise {
  let struc = @kernel.destr_nofunctor(mp, me)
  if idl.is_empty() {
    raise Failure("hd")
  }
  let l = idl[0]
  let spot = (f : (String, @kernel.StructureFieldBody)) => {
    match f {
      (l1, SFBconst(_)) => l == l1
      _ => false
    }
  }
  let before = []
  for f in struc {
    if spot(f) {
      break
    }
    before.push(f)
  }
  env.overwrite_structure(mp, before)
}

// The overwrite functions below are basically a hack to work around the fact
// that extraction breaks all kinds of reasonable invariants regarding modules.
// Due to the way signatures are handled, modules can be overwritten in the
// environment to replace a concrete body by its interface. Needless to say
// that this is probably wildly unsound, but it works good enough (TM).

///|
/// [extract_structure_spec table venv env mp msig]: from a
/// [structure_body] (i.e. a list of [structure_field_body]) to
/// specifications.
fn extract_structure_spec(
  table : State,
  venv : XenvVisit,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  msig : @list.List[(String, @kernel.StructureFieldBody)],
) -> @list.List[(String, MlSpecif)] raise {
  match msig {
    Empty => @list.List([])
    More((l, SFBconst(cb)), tail=msig) => {
      let insts = get_mono_inst_univs(cb.const_universes)
      let c = make_cst(cb, mp, l)
      let consts = insts.map(inst => {
        extract_constant_spec(table, env, c, inst, cb)
      })
      let specs = extract_structure_spec(table, venv, env, mp, msig)
      xenv_fold_specs(venv, l, consts, specs)
    }
    More((l, SFBmind(mib)), tail=msig) => {
      let insts = get_mono_inst_univs(mib.mind_universes)
      let mind = make_mind(mib, mp, l)
      let minds = insts.map(inst => {
        Sind(extraction_extract_inductive(table, env, mind, inst))
      })
      let specs = extract_structure_spec(table, venv, env, mp, msig)
      xenv_fold_specs(venv, l, minds, specs)
    }
    More((_, SFBrules(_)), tail=msig) => {
      let specs = extract_structure_spec(table, venv, env, mp, msig)
      specs
    }
    More((l, SFBmodule(mb)), tail=msig) => {
      let specs = extract_structure_spec(table, venv, env, mp, msig)
      let mp : @kernel.ModPath = MPdot(mp, l)
      let spec = extract_mbody_spec(table, venv, env, mp, mb)
      specs.prepend((l, Smodule(spec)))
    }
    More((l, SFBmodtype(mtb)), tail=msig) => {
      let specs = extract_structure_spec(table, venv, env, mp, msig)
      let mp : @kernel.ModPath = MPdot(mp, l)
      let spec = extract_mbody_spec(table, venv, env, mp, mtb)
      specs.prepend((l, Smodtype(spec)))
    }
  }
}

///|
/// The [List.fold_right fold consts specs] of [extract_structure_spec].
fn xenv_fold_specs(
  venv : XenvVisit,
  l : String,
  consts : @list.List[MlSpec],
  specs : @list.List[(String, MlSpecif)],
) -> @list.List[(String, MlSpecif)] raise {
  let mut acc = specs
  for s in consts.rev() {
    if !logical_spec(s) {
      venv.add_spec_deps(s)
      acc = acc.prepend((l, Spec(s)))
    }
  }
  acc
}

///|
/// [extract_mexpr_spec table venv env mp1 (me_struct_o, me_alg)]: from
/// [module_expression] to specifications.
///
/// Invariant: the [me_alg] given to [extract_mexpr_spec] and
/// [extract_mexpression_spec] should come from a [mod_type_alg] field.
/// This way, any encountered [MEident] should be a true module type.
fn extract_mexpr_spec(
  table : State,
  venv : XenvVisit,
  env : @kernel.Env,
  mp1 : @kernel.ModPath,
  me_struct_o : @kernel.ModuleSignature?,
  me_alg : @kernel.ModuleAlgExpr,
) -> MlModuleType raise {
  match me_alg {
    MEident(mp) => {
      venv.add_mp_all(mp)
      MTident(mp)
    }
    MEwith(me1, WithDef(idl, (c, ctx))) => {
      match ctx {
        None => ()
        Some(auctx) =>
          // XXX
          if auctx.names.quals.is_empty() {
            ()
          } else {
            @lib.user_err(
              @lib.str(
                "Extraction of \"with Definition\" clauses not supported for sort polymorphic definitions.",
              ),
            )
          }
      }
      let (me_struct, _delta) = flatten_modtype(env, mp1, me1, me_struct_o)
      let env1 = env_for_mtb_with_def(env, mp1, me_struct, idl)
      let mt = extract_mexpr_spec(table, venv, env, mp1, None, me1)
      let sg = @engine.EvarMap::from_env(env)
      // cb may contain some kn
      match extract_with_type(table, env1, sg, @engine.of_constr(c)) {
        None => mt
        Some((vl, typ)) => {
          let refs = []
          type_iter_references(r => refs.push(r), typ)
          venv.add_refs(refs)
          MTwith(mt, ML_With_type(InfvInst::empty(), @list.List(idl), vl, typ))
        }
      }
    }
    MEwith(me1, WithMod(idl, mp)) => {
      venv.add_mp_all(mp)
      MTwith(
        extract_mexpr_spec(table, venv, env, mp1, None, me1),
        ML_With_module(@list.List(idl), mp),
      )
    }
    MEapply(_) => {
      // No higher-order module type in OCaml : we use the expanded version
      let (me_struct, _delta) = flatten_modtype(env, mp1, me_alg, me_struct_o)
      extract_msignature_spec(table, venv, env, mp1, me_struct)
    }
  }
}

///|
/// [extract_mexpression_spec table venv env mp1 (me_struct, me_alg)]
fn extract_mexpression_spec(
  table : State,
  venv : XenvVisit,
  env : @kernel.Env,
  mp1 : @kernel.ModPath,
  me_struct : @kernel.ModuleSignature,
  me_alg : @kernel.ModuleExpression,
) -> MlModuleType raise {
  match me_alg {
    MEMoreFunctor(me_alg1) => {
      let (mbid, mtb, me_struct1) = match me_struct {
        MoreFunctor(mbid, mtb, me1) => (mbid, mtb, me1)
        _ => abort("Extract_env.extract_mexpression_spec: assert false")
      }
      let mp : @kernel.ModPath = MPbound(mbid)
      let env1 = env.overwrite_module_parameter(mbid, mtb)
      // [MTfunsig (mbid, spec, body)]: the body first
      let body = extract_mexpression_spec(
        table, venv, env1, mp1, me_struct1, me_alg1,
      )
      let spec = extract_mbody_spec(table, venv, env, mp, mtb)
      MTfunsig(mbid, spec, body)
    }
    MENoFunctor(m) =>
      extract_mexpr_spec(table, venv, env, mp1, Some(me_struct), m)
  }
}

///|
/// [extract_msignature_spec table venv env mp1 sign]
fn extract_msignature_spec(
  table : State,
  venv : XenvVisit,
  env : @kernel.Env,
  mp1 : @kernel.ModPath,
  sign : @kernel.ModuleSignature,
) -> MlModuleType raise {
  match sign {
    NoFunctor(struc) => {
      let env1 = env.overwrite_structure(mp1, struc)
      MTsig(
        mp1,
        extract_structure_spec(table, venv, env1, mp1, @list.List(struc)),
      )
    }
    MoreFunctor(mbid, mtb, me) => {
      let mp : @kernel.ModPath = MPbound(mbid)
      let env1 = env.overwrite_module_parameter(mbid, mtb)
      // [MTfunsig (mbid, spec, body)]: the body first
      let body = extract_msignature_spec(table, venv, env1, mp1, me)
      let spec = extract_mbody_spec(table, venv, env, mp, mtb)
      MTfunsig(mbid, spec, body)
    }
  }
}

///|
/// [extract_mbody_spec table venv env mp mb]
fn extract_mbody_spec(
  table : State,
  venv : XenvVisit,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  mb : @kernel.GenericModuleBody,
) -> MlModuleType raise {
  match @kernel.mod_type_alg(mb) {
    Some(ty) =>
      extract_mexpression_spec(table, venv, env, mp, @kernel.mod_type(mb), ty)
    None => extract_msignature_spec(table, venv, env, mp, @kernel.mod_type(mb))
  }
}

///|
/// [extract_structure table access venv env mp ~all struc]: from a
/// [structure_body] (i.e. a list of [structure_field_body]) to
/// implementations.
///
/// NB: when [all=false], the evaluation order of the list is important:
/// last to first ensures correct dependencies.
fn extract_structure(
  table : State,
  access : @library.IndirectAccessor,
  venv : XenvVisit,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  all~ : Bool,
  struc : @list.List[(String, @kernel.StructureFieldBody)],
) -> @list.List[(String, MlStructureElem)] raise {
  match struc {
    Empty => @list.List([])
    More((l, SFBconst(cb)), tail=struc) => {
      let sg = @engine.EvarMap::from_env(env)
      let (fix, struc) = try factor_fix(env, sg, mp, l, cb, struc) catch {
        XenvImpossible => (None, struc)
        e => raise e
      } noraise {
        (vl, recd, struc) => (Some((vl, recd)), struc)
      }
      let ms = extract_structure(table, access, venv, env, mp, all~, struc)
      let insts = get_mono_inst_univs(cb.const_universes)
      let c = make_cst(cb, mp, l)
      let consts = []
      for inst in insts {
        match fix {
          None => {
            let b = venv.needed_cst(c, inst)
            if all || b {
              let d = extract_constant(table, access, env, c, inst, cb)
              if !b && logical_decl(d) {
                continue
              }
              venv.add_decl_deps(d)
              consts.push((l, SEdecl(d)))
            }
          }
          Some((vc, recd)) => {
            let b = vc.iter().any(vf => venv.needed_cst(vf, inst))
            if all || b {
              let d = extract_fixpoint(table, env, sg, vc, inst, recd)
              if !b && logical_decl(d) {
                continue
              }
              venv.add_decl_deps(d)
              consts.push((l, SEdecl(d)))
            }
          }
        }
      }
      xenv_append(consts, ms)
    }
    More((l, SFBmind(mib)), tail=struc) => {
      let ms = extract_structure(table, access, venv, env, mp, all~, struc)
      let insts = get_mono_inst_univs(mib.mind_universes)
      let mind = make_mind(mib, mp, l)
      let inds = []
      for inst in insts {
        let b = venv.needed_ind(mind, inst)
        if all || b {
          let d = Dind(extraction_extract_inductive(table, env, mind, inst))
          if !b && logical_decl(d) {
            continue
          }
          venv.add_decl_deps(d)
          inds.push((l, SEdecl(d)))
        }
      }
      xenv_append(inds, ms)
    }
    More((l, SFBrules(rrb)), tail=struc) => {
      let inst = InfvInst::empty() // FIXME ?
      let b = rrb.rewrules_rules.iter().any(r => venv.needed_cst(r.0, inst))
      let ms = extract_structure(table, access, venv, env, mp, all~, struc)
      if all || b {
        for r in rrb.rewrules_rules {
          add_symbol_rule(table.get_table(), ConstRef(r.0), l)
        }
        ms
      } else {
        ms
      }
    }
    More((l, SFBmodule(mb)), tail=struc) => {
      let ms = extract_structure(table, access, venv, env, mp, all~, struc)
      let mp : @kernel.ModPath = MPdot(mp, l)
      let all1 = all || venv.needed_mp_all(mp)
      if all1 || venv.needed_mp(mp) {
        ms.prepend(
          (
            l,
            SEmodule(extract_module(table, access, venv, env, mp, all=all1, mb)),
          ),
        )
      } else {
        ms
      }
    }
    More((l, SFBmodtype(mtb)), tail=struc) => {
      let ms = extract_structure(table, access, venv, env, mp, all~, struc)
      let mp : @kernel.ModPath = MPdot(mp, l)
      if all || venv.needed_mp(mp) {
        ms.prepend(
          (l, SEmodtype(extract_mbody_spec(table, venv, env, mp, mtb))),
        )
      } else {
        ms
      }
    }
  }
}

///|
/// [l1 @ l2] for an array [l1].
fn[A] xenv_append(l1 : Array[A], l2 : @list.List[A]) -> @list.List[A] {
  let mut acc = l2
  for i = l1.length() - 1; i >= 0; i = i - 1 {
    acc = acc.prepend(l1[i])
  }
  acc
}

///|
/// [extract_mexpr table access venv env mp me]: from [module_expr] and
/// [module_expression] to implementations.
fn extract_mexpr(
  table : State,
  access : @library.IndirectAccessor,
  venv : XenvVisit,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  me : @kernel.ModuleAlgExpr,
) -> MlModuleExpr raise {
  match me {
    MEwith(_) => abort("Extract_env.extract_mexpr: assert false") // no 'with' syntax for modules
    me if !(lang() is Ocaml) => {
      // In Haskell/Scheme, we expand everything.
      // For now, we also extract everything, dead code will be removed later
      // (see [Modutil.optimize_struct].
      let (sign, delta) = expand_mexpr(env, mp, me)
      extract_msignature(table, access, venv, env, mp, delta, all=true, sign)
    }
    MEident(mp) => {
      if is_modfile(mp) && !table.get_modular() {
        error_MPfile_as_mod(mp, false)
      }
      venv.add_mp_all(mp)
      MEident(mp)
    }
    MEapply(me, arg) => {
      // [Miniml.MEapply (f, a)]: the argument first
      let a = extract_mexpr(table, access, venv, env, mp, MEident(arg))
      let f = extract_mexpr(table, access, venv, env, mp, me)
      MEapply(f, a)
    }
  }
}

///|
/// [extract_mexpression table access venv env mp mty me]
fn extract_mexpression(
  table : State,
  access : @library.IndirectAccessor,
  venv : XenvVisit,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  mty : @kernel.ModuleSignature,
  me : @kernel.ModuleExpression,
) -> MlModuleExpr raise {
  match me {
    MENoFunctor(me) => extract_mexpr(table, access, venv, env, mp, me)
    MEMoreFunctor(me) => {
      let (mbid, mtb, mty) = match mty {
        MoreFunctor(mbid, mtb, mty) => (mbid, mtb, mty)
        NoFunctor(_) => abort("Extract_env.extract_mexpression: assert false")
      }
      let mp1 : @kernel.ModPath = MPbound(mbid)
      let env1 = env.overwrite_module_parameter(mbid, mtb)
      // [Miniml.MEfunctor (mbid, spec, body)]: the body first
      let body = extract_mexpression(table, access, venv, env1, mp, mty, me)
      let spec = extract_mbody_spec(table, venv, env, mp1, mtb)
      MEfunctor(mbid, spec, body)
    }
  }
}

///|
/// [extract_msignature table access venv env mp reso ~all sign]
fn extract_msignature(
  table : State,
  access : @library.IndirectAccessor,
  venv : XenvVisit,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  reso : @kernel.DeltaResolver,
  all~ : Bool,
  sign : @kernel.ModuleSignature,
) -> MlModuleExpr raise {
  match sign {
    NoFunctor(struc) => {
      let env1 = env.overwrite_structure(mp, struc)
      MEstruct(
        mp,
        extract_structure(
          table,
          access,
          venv,
          env1,
          mp,
          all~,
          @list.List(struc),
        ),
      )
    }
    MoreFunctor(mbid, mtb, me) => {
      let mp1 : @kernel.ModPath = MPbound(mbid)
      let env1 = env.overwrite_module_parameter(mbid, mtb)
      // [Miniml.MEfunctor (mbid, spec, body)]: the body first
      let body = extract_msignature(
        table,
        access,
        venv,
        env1,
        mp,
        reso,
        all~,
        me,
      )
      let spec = extract_mbody_spec(table, venv, env, mp1, mtb)
      MEfunctor(mbid, spec, body)
    }
  }
}

///|
/// [extract_module table access venv env mp ~all mb]
fn extract_module(
  table : State,
  access : @library.IndirectAccessor,
  venv : XenvVisit,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  all~ : Bool,
  mb : @kernel.GenericModuleBody,
) -> MlModule raise {
  // A module has an empty [mod_expr] when :
  //  - it is a module variable (for instance X inside a Module F [X:SIG])
  //  - it is a module assumption (Declare Module).
  // Since we look at modules from outside, we shouldn't have variables.
  // But a Declare Module at toplevel seems legal (cf #2525). For the
  // moment we don't support this situation.
  let impl_ = match @kernel.mod_expr(mb) {
    Abstract => error_no_module_expr(mp)
    Algebraic(me) =>
      extract_mexpression(
        table,
        access,
        venv,
        env,
        mp,
        @kernel.mod_type(mb),
        me,
      )
    Struct(reso, sign) => {
      // This module has a signature, otherwise it would be FullStruct.
      // We extract just the elements required by this signature.
      add_labels(venv, mp, @kernel.mod_type(mb))
      let sign = @kernel.annotate_struct_body(sign, @kernel.mod_type(mb))
      extract_msignature(table, access, venv, env, mp, reso, all=false, sign)
    }
    FullStruct =>
      extract_msignature(
        table,
        access,
        venv,
        env,
        mp,
        @kernel.mod_delta(mb),
        all~,
        @kernel.mod_type(mb),
      )
  }
  // Slight optimization: for modules without explicit signatures
  // ([FullStruct] case), we build the type out of the extracted
  // implementation
  let typ = match @kernel.mod_expr(mb) {
    FullStruct => {
      guard @kernel.mod_type_alg(mb) is None else {
        abort("Extract_env.extract_module: assertion failed")
      }
      mtyp_of_mexpr(impl_)
    }
    _ => extract_mbody_spec(table, venv, env, mp, mb)
  }
  { ml_mod_expr: impl_, ml_mod_type: typ, }
}

///|
/// [mono_environment table ~opaque_access refs mpl]
pub fn mono_environment(
  table : State,
  opaque_access~ : @library.IndirectAccessor,
  refs : @list.List[Global],
  mpl : @list.List[@kernel.ModPath],
) -> MlStructure raise {
  let venv = XenvVisit::make()
  for r in refs {
    venv.add_ref(r)
  }
  for mp in mpl {
    venv.add_mp_all(mp)
  }
  let env = @library.Global::env()
  let l = environment_until(None).rev()
  // [List.rev_map]: the elements are processed from the first of [l]
  let mut acc = @list.List([])
  for e in l {
    let (mp, struc) = e
    let s = extract_structure(
      table,
      opaque_access,
      venv,
      env,
      mp,
      all=venv.needed_mp_all(mp),
      struc,
    )
    acc = acc.prepend((mp, s))
  }
  acc
}
