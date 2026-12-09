// Port of interp/modintern.ml: internalization of module expressions
// (from the AST to module algebraic expressions) and their interpretation
// (to kernel module entries).
//
// Deviations:
// * [module_internalization_error] is [ModuleInternalizationErrorKind] and
//   the exception [ModuleInternalizationError] is the suberror
//   [ModuleInternalizationError(ModuleInternalizationErrorKind)] (same
//   convention as [PretypeError] / [PretypeErrorKind] in src/pretyping).
// * The kernel port specialises [Declarations.module_alg_expr] to kernel
//   terms ([@kernel.ModuleAlgExpr], whose [WithDef] carries
//   [(Constr, AbstractContext?)]); the generic OCaml type
//   ['uconstr module_alg_expr] is [ModuleAlgExpr[U]] here (with
//   [WithDeclaration[U]]), so that [module_struct_expr] is
//   [ModuleAlgExpr[(UniverseDeclExpr?, ConstrExpr)]]. As in the kernel
//   port, the field paths of [WithMod]/[WithDef] ([Id.t list] in OCaml)
//   are [Array[String]].
// * [Not_found] raised by [Nametab.locate_module]/[locate_modtype] is
//   [@library.NotFound] and caught exactly where OCaml catches it;
//   [Environ.lookup_module]/[lookup_modtype] (which raise [Not_found] in
//   OCaml, uncaught here) raise [@library.NotFound] when the module is
//   missing.
// * [Constrintern.interp_univ_decl_opt] and [Constrintern.interp_constr]
//   are called directly (constrintern.mbt); [interp_constr] is called
//   without its optional arguments, as in OCaml, and returns
//   [(constr, UState.t)].
// * [assert false] in [lookup_polymorphism] is [abort].

///|
/// [module_internalization_error]
#derive(Eq, Debug)
pub(all) enum ModuleInternalizationErrorKind {
  NotAModuleNorModtype(@library.Qualid)
  NotAModuleType(@library.Qualid)
  NotAModule(@library.Qualid)
  IncorrectWithInModule
  IncorrectModuleApplication
}

///|
/// [exception ModuleInternalizationError of module_internalization_error]
pub(all) suberror ModuleInternalizationError {
  ModuleInternalizationError(ModuleInternalizationErrorKind)
}

///|
/// [module_kind]: module expressions and module types are interpreted
/// relatively to possible functor or functor signature arguments. When the
/// input kind is [ModAny] (i.e. module or module type), we try to
/// interpret this ast as a module, and in case of failure, as a module
/// type. The returned kind is never [ModAny], and it is equal to the input
/// kind when this one isn't [ModAny].
#derive(Eq, Debug)
pub(all) enum ModuleKind {
  Module
  ModType
  ModAny
}

///|
/// ['uconstr Declarations.with_declaration]
#derive(Eq, Debug)
pub(all) enum WithDeclaration[U] {
  WithMod(Array[String], @kernel.ModPath)
  WithDef(Array[String], U)
}

///|
/// ['uconstr Declarations.module_alg_expr]
#derive(Eq, Debug)
pub(all) enum ModuleAlgExpr[U] {
  MEident(@kernel.ModPath)
  MEapply(ModuleAlgExpr[U], @kernel.ModPath)
  MEwith(ModuleAlgExpr[U], WithDeclaration[U])
}

///|
/// [module_struct_expr]
pub type ModuleStructExpr = ModuleAlgExpr[(UniverseDeclExpr?, ConstrExpr)]

// Errors ---------------------------------------------------------------------

///|
/// [error_not_a_module_loc]
fn[T] mint_error_not_a_module_loc(
  kind : ModuleKind,
  loc : @lib.Loc?,
  qid : @library.Qualid,
) -> T raise {
  let e = match kind {
    Module => NotAModule(qid)
    ModType => NotAModuleType(qid)
    ModAny => NotAModuleNorModtype(qid)
  }
  @lib.Loc::raise_with_loc(ModuleInternalizationError(e), loc?)
}

///|
/// [error_incorrect_with_in_module]
fn[T] mint_error_incorrect_with_in_module(loc : @lib.Loc?) -> T raise {
  @lib.Loc::raise_with_loc(
    ModuleInternalizationError(IncorrectWithInModule),
    loc?,
  )
}

///|
/// [error_application_to_module_type]
fn[T] mint_error_application_to_module_type(loc : @lib.Loc?) -> T raise {
  @lib.Loc::raise_with_loc(
    ModuleInternalizationError(IncorrectModuleApplication),
    loc?,
  )
}

///|
/// [lookup_module_or_modtype]: searching for a module name in the Nametab.
/// According to the input module kind, modules or module types or both are
/// searched. The returned kind is never [ModAny], and it is equal to the
/// input kind when this one isn't [ModAny].
fn mint_lookup_module_or_modtype(
  kind : ModuleKind,
  qid : @library.Qualid,
) -> (@kernel.ModPath, ModuleKind) raise {
  let loc = qid.loc
  try {
    if kind == ModType {
      raise @library.NotFound
    }
    let mp = @library.Nametab::locate_module(qid)
    dump_modref(loc?, mp, "mod")
    (mp, Module)
  } catch {
    @library.NotFound =>
      try {
        if kind == Module {
          raise @library.NotFound
        }
        let mp = @library.Nametab::locate_modtype(qid)
        dump_modref(loc?, mp, "modtype")
        (mp, ModType)
      } catch {
        @library.NotFound => mint_error_not_a_module_loc(kind, loc, qid)
        e => raise e
      }
    e => raise e
  }
}

///|
/// [lookup_module]
fn mint_lookup_module(lqid : @library.Qualid) -> @kernel.ModPath raise {
  mint_lookup_module_or_modtype(Module, lqid).0
}

///|
/// [defunctor]
fn mint_defunctor(
  m : @kernel.Functorize[
    @kernel.GenericModuleBody,
    Array[(String, @kernel.StructureFieldBody)],
  ],
) -> Array[(String, @kernel.StructureFieldBody)] {
  match m {
    NoFunctor(m) => m
    MoreFunctor(_, _, m) => mint_defunctor(m)
  }
}

///|
/// [aux m fqid] of [lookup_polymorphism] ([fqid] from index [i]).
fn mint_lookup_polymorphism_aux(
  m : Array[(String, @kernel.StructureFieldBody)],
  fqid : Array[String],
  i : Int,
) -> Bool {
  let n = fqid.length() - i
  if n <= 0 {
    abort("Modintern.lookup_polymorphism: empty path")
  } else if n == 1 {
    let id = fqid[i]
    for field in m {
      let (lab, obj) = field
      if lab == id {
        match obj {
          SFBrules(_) | SFBmodule(_) | SFBmodtype(_) => continue
          SFBmind(mind) => return @kernel.inductive_is_polymorphic(mind)
          SFBconst(const_) =>
            return @kernel.constant_is_polymorphic(const_)
        }
      }
    }
    false // error later
  } else {
    let id = fqid[i]
    fn next(
      body : @kernel.Functorize[
        @kernel.GenericModuleBody,
        Array[(String, @kernel.StructureFieldBody)],
      ],
    ) -> Bool {
      match body {
        MoreFunctor(_) => false // error later
        NoFunctor(body) => mint_lookup_polymorphism_aux(body, fqid, i + 1)
      }
    }

    for field in m {
      let (lab, obj) = field
      if lab == id {
        match obj {
          SFBrules(_) | SFBconst(_) | SFBmind(_) => continue
          SFBmodule(body) => return next(@kernel.mod_type(body))
          // XXX is this valid? If not error later
          SFBmodtype(body) => return next(@kernel.mod_type(body))
        }
      }
    }
    false // error later
  }
}

///|
/// [lookup_polymorphism]
fn mint_lookup_polymorphism(
  env : @kernel.Env,
  base : @kernel.ModPath,
  kind : ModuleKind,
  fqid : Array[String],
) -> Bool raise @library.NotFound {
  let m = match kind {
    Module =>
      match env.lookup_module(base) {
        Some(mb) => @kernel.mod_type(mb)
        None => raise @library.NotFound
      }
    ModType =>
      match env.lookup_modtype(base) {
        Some(mb) => @kernel.mod_type(mb)
        None => raise @library.NotFound
      }
    ModAny => abort("Modintern.lookup_polymorphism: ModAny")
  }
  mint_lookup_polymorphism_aux(mint_defunctor(m), fqid, 0)
}

///|
/// [intern_with_decl]
fn mint_intern_with_decl(
  d : WithDeclarationAst,
) -> WithDeclaration[(UniverseDeclExpr?, ConstrExpr)] raise {
  match d {
    CWith_Module(fqid, qid) =>
      WithMod(fqid.v.to_array(), mint_lookup_module(qid))
    CWith_Definition(fqid, udecl, c) => WithDef(fqid.v.to_array(), (udecl, c))
  }
}

///|
/// [loc_of_module]
fn mint_loc_of_module(l : @lib.CAst[@library.FullPath]) -> @lib.Loc? {
  l.loc
}

///|
/// [intern_module_ast]: module internalization, i.e. from AST to module
/// expression. Invariant: the returned kind is never [ModAny], and it is
/// equal to the input kind when this one isn't [ModAny].
pub fn intern_module_ast(
  kind : ModuleKind,
  m : ModuleAst,
) -> (ModuleStructExpr, @kernel.ModPath, ModuleKind) raise {
  match m.v {
    CMident(qid) => {
      let (mp, kind) = mint_lookup_module_or_modtype(kind, qid)
      (MEident(mp), mp, kind)
    }
    CMapply(me1, me2) => {
      let (me1_, base, kind1) = intern_module_ast(kind, me1)
      let (mp2, kind2) = mint_lookup_module_or_modtype(ModAny, me2)
      if kind2 == ModType {
        mint_error_application_to_module_type(mint_loc_of_module(me2))
      }
      (MEapply(me1_, mp2), base, kind1)
    }
    CMwith(me, decl) => {
      let (me, base, kind) = intern_module_ast(kind, me)
      if kind == Module {
        mint_error_incorrect_with_in_module(m.loc)
      }
      let decl = mint_intern_with_decl(decl)
      (MEwith(me, decl), base, kind)
    }
  }
}

///|
/// [interp_with_decl]
fn mint_interp_with_decl(
  env : @kernel.Env,
  base : @kernel.ModPath,
  kind : ModuleKind,
  d : WithDeclaration[(UniverseDeclExpr?, ConstrExpr)],
) -> (@kernel.WithDeclaration, @kernel.ContextSet) raise {
  match d {
    WithMod(fqid, mp) => (WithMod(fqid, mp), @kernel.empty_context_set)
    WithDef(fqid, (udecl, c)) => {
      let (sigma, udecl) = interp_univ_decl_opt(env, udecl)
      let (c, ectx) = interp_constr(env, sigma, c)
      let poly = mint_lookup_polymorphism(env, base, kind, fqid)
      // MS: FIXME: no sortpoly/cumulative support
      let poly = @engine.PolyFlags::of_univ_poly(poly)
      match ectx.check_univ_decl(poly~, udecl).0 {
        PolymorphicEntry(ctx) => {
          let (inst, ctx) = @kernel.abstract_universes(ctx)
          let c = @engine.Vars::subst_univs_level_constr(
            @kernel.make_instance_subst(inst),
            c,
          )
          let c = @engine.to_constr(sigma, c)
          (WithDef(fqid, (c, Some(ctx))), @kernel.empty_context_set)
        }
        MonomorphicEntry(ctx, subst) => {
          let c = @engine.to_constr(sigma, c)
          let c = @kernel.subst_univs_level_constr(
            @kernel.SortLevelSubst::of_levels(subst),
            c,
          )
          (WithDef(fqid, (c, None)), ctx)
        }
      }
    }
  }
}

///|
/// [interp_module_ast env kind base m cst]
fn mint_interp_module_ast(
  env : @kernel.Env,
  kind : ModuleKind,
  base : @kernel.ModPath,
  m : ModuleStructExpr,
  cst : @kernel.ContextSet,
) -> (@kernel.ModuleAlgExpr, @kernel.ContextSet) raise {
  match m {
    MEident(mp) => (MEident(mp), cst)
    MEapply(me, mp) => {
      let (me_, cst) = mint_interp_module_ast(env, kind, base, me, cst)
      (MEapply(me_, mp), cst)
    }
    MEwith(me, decl) => {
      let (me, cst) = mint_interp_module_ast(env, kind, base, me, cst)
      let (decl, cst_) = mint_interp_with_decl(env, base, kind, decl)
      let cst = cst.union(cst_)
      (MEwith(me, decl), cst)
    }
  }
}

///|
/// [interp_module_ast]: module interpretation, i.e. from module expression
/// to typed module entry.
pub fn interp_module_ast(
  env : @kernel.Env,
  kind : ModuleKind,
  base : @kernel.ModPath,
  m : ModuleStructExpr,
) -> (@kernel.ModuleAlgExpr, @kernel.ContextSet) raise {
  mint_interp_module_ast(env, kind, base, m, @kernel.empty_context_set)
}
