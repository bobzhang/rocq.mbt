// Port of plugins/ltac/comRewrite.ml: the commands [Add Relation],
// [Add Setoid], [Add Morphism], [Declare Morphism] (generalized rewriting).
//
// Deviations:
// * The error printer of [Rewrite.RewriteFailure] ("setoid rewrite failed:
//   " ++ the pretype error), registered by this module upstream, is
//   registered by src/tactics/rewrite_part2.mbt ([fn init]), so that
//   src/tactics can print it without the plugin; it is not registered a
//   second time here.
// * [rewrite_attributes] (abstract upstream) is the struct
//   [RewriteAttributes]; [Hints.hint_locality] is [@library.Locality].
// * [PropGlobal] (the subset of rewrite.ml's [PropGlobal] redefined here)
//   is the private functions [crw_respectful_ref], [crw_proper_class],
//   [crw_proper_proj]. [Rocqlib.lib_ref] raises [@library.NotFoundRef];
//   the [Option.get] of [proper_class] raises
//   [@clib.InvalidArgument("option is None")].
// * [Array.chop] with a negative length (an [App] of [respectful] with fewer
//   than two arguments) raises [Failure("Array.chop")] as upstream.
// * The [assert false] of the hook of [add_morphism_interactive] (a
//   non-constant reference) aborts.
// * The deprecation warnings raise ([CWarnings] warnings may be errors), so
//   the commands raise.
// * Private helpers carry the prefix [crw_].

///|
/// [rewrite_attributes]
pub(all) struct RewriteAttributes {
  poly : @engine.PolyFlags
  locality : @library.Locality
}

///|
/// [classes_dirpath]: [Corelib.Classes].
let crw_classes_dirpath : @kernel.DirPath = @kernel.DirPath::make([
  "Corelib", "Classes",
])

///|
/// [init_setoid ()]
fn crw_init_setoid() -> Unit raise {
  if @library.is_dirpath_prefix_of(
      crw_classes_dirpath,
      @library.dirpath_of_path(@library.Lib::cwd()),
    ) {
    ()
  } else {
    @library.check_required_library(["Corelib", "Setoids", "Setoid"])
  }
}

///|
/// [rewrite_attributes]
pub let rewrite_attributes : @vernac.Attribute[RewriteAttributes] = @vernac.Attributes::bind(
  @vernac.Attributes::combine(
    @vernac.attr_poly(Definition),
    @vernac.attr_locality,
  ),
  pl => {
    let (poly, locality) = pl
    let locality : @library.Locality = if @library.make_section_locality(
        locality,
      ) {
      Local
    } else {
      SuperGlobal
    }
    @vernac.Attributes::return_({ poly, locality, })
  },
)

// Utility functions

///|
/// [PropGlobal.respectful_ref ()]
fn crw_respectful_ref() -> @kernel.GlobRef raise {
  @library.lib_ref("rewrite.prop.respectful")
}

///|
/// [PropGlobal.proper_class ()]
fn crw_proper_class() -> @pretyping.Typeclass raise {
  match
    @pretyping.class_info(
      @library.Global::env(),
      @library.lib_ref("rewrite.prop.Proper"),
    ) {
    Some(c) => c
    None => raise @clib.InvalidArgument("option is None")
  }
}

///|
/// [PropGlobal.proper_proj ()]
fn crw_proper_proj() -> @kernel.GlobRef raise {
  @library.lib_ref("rewrite.prop.proper_prf")
}

///|
/// [deprecated_add_relation]
let crw_deprecated_add_relation : @lib.WarnMsg[@list.List[String]] = @lib.CWarnings::create(
  name="deprecated-add-relation",
  category=@lib.Deprecation::get_generic_cat("9.4"),
  l => {
    let seq = @lib.pr_sequence(s => @lib.str(s), l) + @lib.str(".")
    @lib.str(
      "The command Add (Parametric) Relation is deprecated. Declare instead instances for the following classes: ",
    ) +
    seq
  },
)

///|
/// [deprecated_add_setoid]
let crw_deprecated_add_setoid : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="deprecated-add-setoid",
  category=@lib.Deprecation::get_generic_cat("9.4"),
  _ => {
    @lib.str(
      "The command Add (Parametric) Setoid is deprecated. Declare instead instances for the following classes: Reflexive Symmetric Transitive Equivalence.",
    )
  },
)

///|
/// [deprecated_add_morphism]
let crw_deprecated_add_morphism : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="deprecated-add-morphism",
  category=@lib.Deprecation::get_generic_cat("9.4"),
  _ => {
    @lib.str(
      "The command Add (Parametric) Morphism is deprecated. Declare instead instances for the class Proper.",
    )
  },
)

///|
/// [deprecated_add_relation l]
fn crw_warn_add_relation(l : Array[String]) -> Unit raise {
  crw_deprecated_add_relation.warn(@list.List(l))
}

// By default the strategy for "rewrite_db" is top-down

///|
/// [mkappc s l]
fn crw_mkappc(
  s : String,
  l : @list.List[@interp.ConstrExpr],
) -> @interp.ConstrExpr {
  @lib.CAst::make(CAppExpl((@library.qualid_of_ident(s), None), l))
}

///|
/// [declare_an_instance {v=n; loc} s args]
fn crw_declare_an_instance(
  n : @lib.CAst[String],
  s : String,
  args : @list.List[@interp.ConstrExpr],
) -> (@interp.NameDecl, @interp.ConstrExpr) raise {
  // OCaml evaluates the components of the pair right to left.
  let t : @interp.ConstrExpr = @lib.CAst::make(
    CAppExpl((@library.qualid_of_string(s), None), args),
  )
  ((@lib.CAst::make(loc?=n.loc, @kernel.Name::Name(n.v)), None), t)
}

///|
/// [declare_instance a aeq n s]
fn crw_declare_instance(
  a : @interp.ConstrExpr,
  aeq : @interp.ConstrExpr,
  n : @lib.CAst[String],
  s : String,
) -> (@interp.NameDecl, @interp.ConstrExpr) raise {
  crw_declare_an_instance(n, s, @list.List([a, aeq]))
}

///|
/// [anew_instance atts binders (name, t) fields]
fn crw_anew_instance(
  atts : RewriteAttributes,
  binders : @list.List[@interp.LocalBinderExpr],
  instance : (@interp.NameDecl, @interp.ConstrExpr),
  fields : @list.List[(@library.Qualid, @interp.ConstrExpr)],
) -> Unit raise {
  let (name, t) = instance
  let _id : @lib.CAst[String] = @vernac.new_instance(
    sealed_=false,
    poly=atts.poly,
    locality=atts.locality,
    name,
    binders,
    t,
    (true, @lib.CAst::make(CRecord(None, fields))),
    @tactics.empty_hint_info(),
  )
}

///|
/// [add_suffix n suff]
fn crw_add_suffix(n : @lib.CAst[String], suff : String) -> @lib.CAst[String] {
  n.map(n => @engine.add_suffix(n, suff))
}

///|
/// [declare_instance_refl atts binders a aeq n lemma]
fn crw_declare_instance_refl(
  atts : RewriteAttributes,
  binders : @list.List[@interp.LocalBinderExpr],
  a : @interp.ConstrExpr,
  aeq : @interp.ConstrExpr,
  n : @lib.CAst[String],
  lemma : @interp.ConstrExpr,
) -> Unit raise {
  let instance = crw_declare_instance(
    a,
    aeq,
    crw_add_suffix(n, "_Reflexive"),
    "Corelib.Classes.RelationClasses.Reflexive",
  )
  crw_anew_instance(
    atts,
    binders,
    instance,
    @list.List([(@library.qualid_of_ident("reflexivity"), lemma)]),
  )
}

///|
/// [declare_instance_sym atts binders a aeq n lemma]
fn crw_declare_instance_sym(
  atts : RewriteAttributes,
  binders : @list.List[@interp.LocalBinderExpr],
  a : @interp.ConstrExpr,
  aeq : @interp.ConstrExpr,
  n : @lib.CAst[String],
  lemma : @interp.ConstrExpr,
) -> Unit raise {
  let instance = crw_declare_instance(
    a,
    aeq,
    crw_add_suffix(n, "_Symmetric"),
    "Corelib.Classes.RelationClasses.Symmetric",
  )
  crw_anew_instance(
    atts,
    binders,
    instance,
    @list.List([(@library.qualid_of_ident("symmetry"), lemma)]),
  )
}

///|
/// [declare_instance_trans atts binders a aeq n lemma]
fn crw_declare_instance_trans(
  atts : RewriteAttributes,
  binders : @list.List[@interp.LocalBinderExpr],
  a : @interp.ConstrExpr,
  aeq : @interp.ConstrExpr,
  n : @lib.CAst[String],
  lemma : @interp.ConstrExpr,
) -> Unit raise {
  let instance = crw_declare_instance(
    a,
    aeq,
    crw_add_suffix(n, "_Transitive"),
    "Corelib.Classes.RelationClasses.Transitive",
  )
  crw_anew_instance(
    atts,
    binders,
    instance,
    @list.List([(@library.qualid_of_ident("transitivity"), lemma)]),
  )
}

///|
/// [declare_relation atts ?binders a aeq n refl symm trans]
pub fn declare_relation(
  atts : RewriteAttributes,
  binders~ : @list.List[@interp.LocalBinderExpr] = @list.List([]),
  a : @interp.ConstrExpr,
  aeq : @interp.ConstrExpr,
  n : @lib.CAst[String],
  refl : @interp.ConstrExpr?,
  symm : @interp.ConstrExpr?,
  trans : @interp.ConstrExpr?,
) -> Unit raise {
  crw_init_setoid()
  let instance = crw_declare_instance(
    a,
    aeq,
    crw_add_suffix(n, "_relation"),
    "Corelib.Classes.RelationClasses.RewriteRelation",
  )
  crw_anew_instance(atts, binders, instance, @list.List([]))
  match (refl, symm, trans) {
    (None, None, None) => crw_warn_add_relation(["RewriteRelation"])
    (Some(lemma1), None, None) => {
      crw_declare_instance_refl(atts, binders, a, aeq, n, lemma1)
      crw_warn_add_relation(["RewriteRelation", "Reflexive"])
    }
    (None, Some(lemma2), None) => {
      crw_declare_instance_sym(atts, binders, a, aeq, n, lemma2)
      crw_warn_add_relation(["RewriteRelation", "Symmetric"])
    }
    (None, None, Some(lemma3)) => {
      crw_declare_instance_trans(atts, binders, a, aeq, n, lemma3)
      crw_warn_add_relation(["RewriteRelation", "Transitive"])
    }
    (Some(lemma1), Some(lemma2), None) => {
      crw_declare_instance_refl(atts, binders, a, aeq, n, lemma1)
      crw_declare_instance_sym(atts, binders, a, aeq, n, lemma2)
      crw_warn_add_relation(["RewriteRelation", "Reflexive", "Symmetric"])
    }
    (Some(lemma1), None, Some(lemma3)) => {
      crw_declare_instance_refl(atts, binders, a, aeq, n, lemma1)
      crw_declare_instance_trans(atts, binders, a, aeq, n, lemma3)
      let instance = crw_declare_instance(
        a, aeq, n, "Corelib.Classes.RelationClasses.PreOrder",
      )
      crw_anew_instance(
        atts,
        binders,
        instance,
        @list.List([
          (@library.qualid_of_ident("PreOrder_Reflexive"), lemma1),
          (@library.qualid_of_ident("PreOrder_Transitive"), lemma3),
        ]),
      )
      crw_warn_add_relation([
        "RewriteRelation", "Reflexive", "Transitive", "PreOrder",
      ])
    }
    (None, Some(lemma2), Some(lemma3)) => {
      crw_declare_instance_sym(atts, binders, a, aeq, n, lemma2)
      crw_declare_instance_trans(atts, binders, a, aeq, n, lemma3)
      let instance = crw_declare_instance(
        a, aeq, n, "Corelib.Classes.RelationClasses.PER",
      )
      crw_anew_instance(
        atts,
        binders,
        instance,
        @list.List([
          (@library.qualid_of_ident("PER_Symmetric"), lemma2),
          (@library.qualid_of_ident("PER_Transitive"), lemma3),
        ]),
      )
      crw_warn_add_relation([
        "RewriteRelation", "Symmetric", "Transitive", "PER",
      ])
    }
    (Some(lemma1), Some(lemma2), Some(lemma3)) => {
      crw_declare_instance_refl(atts, binders, a, aeq, n, lemma1)
      crw_declare_instance_sym(atts, binders, a, aeq, n, lemma2)
      crw_declare_instance_trans(atts, binders, a, aeq, n, lemma3)
      let instance = crw_declare_instance(
        a, aeq, n, "Corelib.Classes.RelationClasses.Equivalence",
      )
      crw_anew_instance(
        atts,
        binders,
        instance,
        @list.List([
          (@library.qualid_of_ident("Equivalence_Reflexive"), lemma1),
          (@library.qualid_of_ident("Equivalence_Symmetric"), lemma2),
          (@library.qualid_of_ident("Equivalence_Transitive"), lemma3),
        ]),
      )
      crw_warn_add_relation([
        "RewriteRelation", "Reflexive", "Symmetric", "Transitive", "Equivalence",
      ])
    }
  }
}

///|
/// [cHole]
fn crw_c_hole() -> @interp.ConstrExpr {
  @lib.CAst::make(CHole(None))
}

///|
/// [proper_projection env sigma r ty]
fn crw_proper_projection(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.Constr,
  ty : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let rel_vect = (n : Int32, m : Int32) => {
    Array::makei(m, i => @engine.mk_rel(n + m - i))
  }
  let (ctx, inst) = @engine.decompose_prod_decls_e(sigma, ty)
  let (_mor, args) = @engine.dest_app(sigma, inst)
  let instarg = @kernel.mk_app(r, rel_vect(0, ctx.length()))
  let (sigma, proj) = sigma.fresh_global(env, crw_proper_proj())
  let app = @kernel.mk_app(proj, args + [instarg])
  (sigma, @engine.it_mk_lambda_or_letin_e(app, ctx))
}

///|
/// The [aux] of [declare_projection]: the number of nested [respectful]s.
fn crw_count_respectful(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Int32 raise {
  match @engine.kind(sigma, t) {
    App(f, [_a, _a2, _rel, rel2]) if @engine.is_ref_x(
        env,
        sigma,
        crw_respectful_ref(),
        f,
      ) => crw_count_respectful(env, sigma, rel2) + 1
    _ => 0
  }
}

///|
/// [declare_projection {v=name; loc} instance_id r]
fn crw_declare_projection(
  n : @lib.CAst[String],
  _instance_id : @lib.CAst[String],
  r : @kernel.GlobRef,
) -> Unit raise {
  let name = n.v
  let loc = n.loc
  let env = @library.Global::env()
  let poly = env.is_polymorphic(r)
  let poly = @engine.PolyFlags::of_univ_poly(poly) // FIXME: cumulativity not handled
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, c) = sigma.fresh_global(env, r)
  let ty = @pretyping.get_type_of(env, sigma, c)
  let (sigma, body) = crw_proper_projection(env, sigma, c, ty)
  let (sigma, typ) = @pretyping.type_of(env, sigma, body)
  let (ctx, typ) = @engine.decompose_prod_decls_e(sigma, typ)
  let typ = {
    let n = {
      let init = match @engine.kind(sigma, typ) {
        App(f, args) if @engine.is_ref_x(env, sigma, crw_respectful_ref(), f) => {
          let k = args.length() - 2
          if k < 0 {
            raise Failure("Array.chop")
          }
          @kernel.mk_app(f, args[0:k].to_owned())
        }
        _ => typ
      }
      crw_count_respectful(env, sigma, init)
    }
    let (ctx, ccl) = @pretyping.whd_decompose_prod_n(env, sigma, 3 * n, typ)
    @engine.it_mk_prod(ccl, ctx)
  }
  let types = Some(@engine.it_mk_prod_or_letin_e(typ, ctx))
  let kind : @interp.LogicalKind = IsDefinition(Definition)
  let impargs = @list.List([])
  let udecl = @engine.default_univ_decl
  let cinfo = @vernac.CInfo::make(loc?, name~, impargs~, typ=types)
  let info = @vernac.DeclareInfo::make(kind~, udecl~, poly~)
  let _r : @kernel.GlobRef = @vernac.declare_definition(
    cinfo~,
    info~,
    opaque_=false,
    body~,
    sigma,
  )
}

///|
/// [add_setoid atts binders a aeq t n]
pub fn add_setoid(
  atts : RewriteAttributes,
  binders : @list.List[@interp.LocalBinderExpr],
  a : @interp.ConstrExpr,
  aeq : @interp.ConstrExpr,
  t : @interp.ConstrExpr,
  n : @lib.CAst[String],
) -> Unit raise {
  crw_init_setoid()
  crw_declare_instance_refl(
    atts,
    binders,
    a,
    aeq,
    n,
    crw_mkappc("Seq_refl", @list.List([a, aeq, t])),
  )
  crw_declare_instance_sym(
    atts,
    binders,
    a,
    aeq,
    n,
    crw_mkappc("Seq_sym", @list.List([a, aeq, t])),
  )
  crw_declare_instance_trans(
    atts,
    binders,
    a,
    aeq,
    n,
    crw_mkappc("Seq_trans", @list.List([a, aeq, t])),
  )
  let instance = crw_declare_instance(
    a, aeq, n, "Corelib.Classes.RelationClasses.Equivalence",
  )
  crw_anew_instance(
    atts,
    binders,
    instance,
    @list.List([
      (
        @library.qualid_of_ident("Equivalence_Reflexive"),
        crw_mkappc("Seq_refl", @list.List([a, aeq, t])),
      ),
      (
        @library.qualid_of_ident("Equivalence_Symmetric"),
        crw_mkappc("Seq_sym", @list.List([a, aeq, t])),
      ),
      (
        @library.qualid_of_ident("Equivalence_Transitive"),
        crw_mkappc("Seq_trans", @list.List([a, aeq, t])),
      ),
    ]),
  )
  crw_deprecated_add_setoid.warn(())
}

///|
/// [add_morphism_as_parameter atts m n]
pub fn add_morphism_as_parameter(
  atts : RewriteAttributes,
  m : @interp.ConstrExpr,
  n : @lib.CAst[String],
) -> Unit raise {
  crw_init_setoid()
  let instance_id = crw_add_suffix(n, "_Proper")
  let env = @library.Global::env()
  let evd = @engine.EvarMap::from_env(env)
  let kind : @interp.LogicalKind = IsAssumption(Logical)
  let udecl = @engine.default_univ_decl
  let (evd, types) = @tactics.RewriteInternal::build_morphism_signature(
    env, evd, m,
  )
  let (_evd, pe) = @vernac.prepare_parameter(
    poly=atts.poly,
    udecl~,
    types~,
    evd,
  )
  let cst = @vernac.declare_constant(
    loc?=instance_id.loc,
    name=instance_id.v,
    kind~,
    ParameterEntry(pe),
  )
  let cst : @kernel.GlobRef = ConstRef(cst)
  @vernac.ClassesInternal::add_instance(
    crw_proper_class(),
    @tactics.empty_hint_info(),
    atts.locality,
    cst,
  )
  crw_declare_projection(n, instance_id, cst)
  crw_deprecated_add_morphism.warn(())
}

///|
/// [add_morphism_interactive atts ~tactic m n]
pub fn add_morphism_interactive(
  atts : RewriteAttributes,
  tactic~ : @engine.Tactic[Unit],
  m : @interp.ConstrExpr,
  n : @lib.CAst[String],
) -> @vernac.DeclareProof raise {
  crw_init_setoid()
  let instance_id = crw_add_suffix(n, "_Proper")
  let env = @library.Global::env()
  let evd = @engine.EvarMap::from_env(env)
  let (evd, morph) = @tactics.RewriteInternal::build_morphism_signature(
    env, evd, m,
  )
  let kind : @interp.LogicalKind = IsDefinition(Instance)
  let hook = (s : @vernac.DeclareHookS) => {
    match s.dref {
      ConstRef(cst) => {
        @vernac.ClassesInternal::add_instance(
          crw_proper_class(),
          @tactics.empty_hint_info(),
          atts.locality,
          ConstRef(cst),
        )
        crw_declare_projection(n, instance_id, ConstRef(cst))
      }
      _ => abort("Assert_failure: ComRewrite.add_morphism_interactive")
    }
  }
  let hook = @vernac.DeclareHook::make(hook)
  let proof = @lib.Flags::silently(
    _ => {
      let cinfo = @vernac.CInfo::make(
        loc?=instance_id.loc,
        name=instance_id.v,
        typ=morph,
      )
      let info = @vernac.DeclareInfo::make(poly=atts.poly, hook~, kind~)
      let lemma = @vernac.DeclareProof::start(cinfo~, info~, evd)
      @vernac.DeclareProof::by(@library.Global::env(), tactic, lemma).0
    },
    (),
  )
  crw_deprecated_add_morphism.warn(())
  proof
}

///|
/// [add_morphism atts ~tactic binders m s n]
pub fn add_morphism(
  atts : RewriteAttributes,
  tactic~ : @engine.Tactic[Unit],
  binders : @list.List[@interp.LocalBinderExpr],
  m : @interp.ConstrExpr,
  s : @interp.ConstrExpr,
  n : @lib.CAst[String],
) -> @vernac.DeclareProof raise {
  crw_init_setoid()
  let instance_id = crw_add_suffix(n, "_Proper")
  let instance_name : @interp.NameDecl = (
    @lib.CAst::make(loc?=instance_id.loc, @kernel.Name::Name(instance_id.v)),
    None,
  )
  let instance_t : @interp.ConstrExpr = @lib.CAst::make(
    CAppExpl(
      (@library.qualid_of_string("Corelib.Classes.Morphisms.Proper"), None),
      @list.List([crw_c_hole(), s, m]),
    ),
  )
  let (_id, lemma) = @vernac.new_instance_interactive(
    locality=atts.locality,
    poly=atts.poly,
    instance_name,
    binders,
    instance_t,
    tac=tactic,
    hook=gr => crw_declare_projection(n, instance_id, gr),
    @tactics.empty_hint_info(),
    None,
  )
  crw_deprecated_add_morphism.warn(())
  lemma // no instance body -> always open proof
}
