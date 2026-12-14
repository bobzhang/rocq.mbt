// Port of vernac/synterp.ml (+ synterp.mli): the syntactic interpretation
// phase of vernacular commands. The main entry point is [synterp_control],
// which transforms a [vernac_control] into a [vernac_control_entry]
// (Require, Import, Module, Section, Notation, Set, Load, ... have their
// syntactic effects here).
//
// Names: [Synterp.get_default_proof_mode] is
// [Synterp::get_default_proof_mode] (namespace [Synterp]; Pvernac keeps the
// plain [get_default_proof_mode]); [synterp_entry] is [SynterpEntry]
// ([EVernacNotation(local_~, decl~)], [EVernacSetOption(export_~, key~,
// value~)]), [vernac_entry] is [VernacEntry], [vernac_control_entry] is
// [VernacControlEntry]; [module_entry] is [ModuleEntry]; the exceptions
// [UnmappedLibrary] / [NotFoundLibrary] are suberrors.
//
// Deviations:
// - [Envars.expand_path_macros] (lib/envars.ml) is ported here
//   ([syn_expand_path_macros]); environment variables are read with
//   [@env.get_env_var] (without the [coq_environment.txt] fallback of
//   [Boot.Util.getenv_opt]), and [~user] (OCaml's [Unix.getpwnam]) cannot
//   be resolved: it raises [@library.NotFound], as [getpwnam] on an unknown
//   user.
// - [Load] reads the source file through the hook
//   [set_source_file_reader] ([open_utf8_file_in]: the reader returns the
//   contents of the file, a leading UTF-8 byte order mark is dropped); the
//   default reader aborts ("no file system installed"), like Loadpath's
//   file system. [Sys.getcwd] / [Sys.chdir] (Cd) are those of the Loadpath
//   file system ([set_file_system]).
// - [Coq_config.gc_ramp_up] (GC tuning) just runs its argument.
// - [Nametab.locate_module]'s [Not_found] is [@library.NotFound] (looked
//   up through located errors).

///|
/// Namespace for the functions of OCaml's [Synterp] module whose plain
/// names are taken in the package.
pub enum Synterp {}

///|
/// [Synterp.get_default_proof_mode]: default proof mode set by
/// [start_proof].
pub fn Synterp::get_default_proof_mode() -> ProofMode {
  get_default_proof_mode()
}

///|
/// [Synterp.module_locality]
pub let module_locality : Attribute[Bool] = Attributes::bind(attr_locality, l => {
  Attributes::return_(@library.make_module_locality(l))
})

///|
/// [Synterp.with_locality ~atts f]
pub fn[A] with_locality(atts~ : VernacFlags, f : (Bool?) -> A raise) -> A raise {
  let local_ = Attributes::parse(attr_locality, atts)
  f(local_)
}

///|
/// [Synterp.with_module_locality ~atts f]
pub fn[A] with_module_locality(
  atts~ : VernacFlags,
  f : (Bool) -> A raise,
) -> A raise {
  let module_local = Attributes::parse(module_locality, atts)
  f(module_local)
}

///|
/// [warn_legacy_export_set]
let syn_warn_legacy_export_set : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="legacy-export-set",
  category=@lib.Deprecation::get_generic_cat("8.18"),
  _ => {
    @lib.strbrk(
      "Syntax \"Export Set\" is deprecated, use the attribute syntax \"#[export] Set\" instead.",
    )
  },
)

///|
/// [warnings_att]
let syn_warnings_att : Attribute[String?] = attribute_of_list([
  ("warnings", payload_parser(cat=(a, b) => a + b, name="warnings")),
  ("warning", payload_parser(cat=(a, b) => a + b, name="warning")),
])

///|
/// [Synterp.with_generic_atts ~check atts f]: runs [f] on the attributes
/// other than [warnings], with the given warning flags.
pub fn[A] with_generic_atts(
  check~ : Bool,
  atts : VernacFlags,
  f : (VernacFlags) -> A raise,
) -> A raise {
  let (atts, warnings) = Attributes::parse_with_extra(syn_warnings_att, atts)
  match warnings {
    None => f(atts)
    Some(warnings) => {
      if check {
        @lib.CWarnings::check_unknown_warnings(warnings)
      }
      @lib.CWarnings::with_warn(warnings, _ => f(atts), ())
    }
  }
}

///|
/// [Synterp.module_entry]
pub type ModuleEntry = ModuleExpr

///|
/// [Synterp.synterp_entry]
pub(all) enum SynterpEntry {
  EVernacNoop
  EVernacNotation(local_~ : Bool, decl~ : NotationInterpretationDecl)
  EVernacBeginSection(Lident)
  EVernacEndSegment(Lident)
  EVernacRequire(
    @list.List[LibraryT],
    @list.List[@kernel.DirPath],
    ExportWithCats?,
    @list.List[(@library.Qualid, ImportFilterExpr)],
  )
  EVernacImport(
    (@library.ExportFlag, @library.OpenFilter),
    @list.List[(@lib.CAst[@kernel.ModPath], ImportFilterExpr)],
  )
  EVernacDeclareMLModule(InterpFun)
  EVernacDeclareModule(
    @library.LibExport,
    Lident,
    ModuleParamsExpr,
    ModuleEntry,
  )
  EVernacDefineModule(
    @library.LibExport,
    Lident,
    ModuleParamsExpr,
    @list.List[((@library.ExportFlag, @library.OpenFilter), @kernel.ModPath)],
    ModuleSignature[ModuleEntry],
    @list.List[ModuleEntry],
  )
  EVernacDeclareModuleType(
    Lident,
    ModuleParamsExpr,
    @list.List[((@library.ExportFlag, @library.OpenFilter), @kernel.ModPath)],
    @list.List[ModuleEntry],
    @list.List[ModuleEntry],
  )
  EVernacInclude(@list.List[ModuleExpr])
  EVernacSetOption(
    export_~ : Bool,
    key~ : @library.OptionName,
    value~ : OptionSetting,
  )
  EVernacLoad(VerboseFlag, @list.List[(VernacControlEntry, VernacstateSynterp)])
  EVernacExtend(TypedVernac)
}

///|
/// [Synterp.vernac_entry]
pub type VernacEntry = VernacExprGen[SynterpEntry]

///|
/// [Synterp.vernac_control_entry]: elaborated vernacular expressions,
/// after the syntactic interpretation phase and before full interpretation.
pub type VernacControlEntry = @lib.CAst[
  VernacControlGenR[ControlEntry[VernacstateSynterp], SynterpEntry],
]

///|
/// [synterp_reserved_notation ~module_local ~infix l]
fn syn_synterp_reserved_notation(
  module_local~ : Bool,
  infix~ : Bool,
  l : (Lstring, @list.List[@lib.CAst[SyntaxModifier]]),
) -> Unit raise {
  add_reserved_notation(local_=module_local, infix~, l)
}

///|
/// [synterp_custom_entry ~module_local s]
fn syn_synterp_custom_entry(module_local~ : Bool, s : String) -> Unit raise {
  declare_custom_entry(module_local, s)
}

///|
/// [import_module_syntax_with_filter ~export cats m f]: assumes [cats] is
/// irrelevant if [f] is [ImportNames].
fn syn_import_module_syntax_with_filter(
  export_~ : @library.ExportFlag,
  cats : @library.OpenFilter,
  m : @kernel.ModPath,
  f : ImportFilterExpr,
) -> Unit raise {
  match f {
    ImportAll => DeclaremodsSynterp::import_module(cats, export_flag=export_, m)
    ImportNames(_) => ()
  }
}

///|
/// [synterp_import_mod (export, cats) qid f]
fn syn_synterp_import_mod(
  export_cats : (@library.ExportFlag, @library.OpenFilter),
  qid : @library.Qualid,
  f : ImportFilterExpr,
) -> @kernel.ModPath raise {
  let (export_, cats) = export_cats
  let loc = qid.loc
  let m = @library.Nametab::locate_module(qid) catch {
    e =>
      match @lib.Loc::strip(e) {
        @library.NotFound =>
          @lib.CErrors::user_err(
            loc?,
            @lib.str("Cannot find module ") + @library.pr_qualid(qid),
          )
        _ => raise e
      }
  }
  syn_import_module_syntax_with_filter(export_~, cats, m, f)
  m
}

///|
/// [synterp_import_cats cats]
fn syn_synterp_import_cats(
  cats : ImportCategories?,
) -> @library.OpenFilter raise {
  match cats {
    Some(cats) =>
      @library.make_filter(finite=!cats.negative, cats.import_cats.to_array())
    None => @library.unfiltered
  }
}

///|
/// [on_snd synterp_import_cats] on an [export_with_cats]
fn syn_export_with_filter(
  export_ : ExportWithCats,
) -> (@library.ExportFlag, @library.OpenFilter) raise {
  (export_.0, syn_synterp_import_cats(export_.1))
}

///|
/// [check_no_filter_when_using_cats l]
fn syn_check_no_filter_when_using_cats(
  l : @list.List[(@library.Qualid, ImportFilterExpr)],
) -> Unit raise {
  for x in l {
    match x {
      (_, ImportAll) => ()
      (q, ImportNames(_)) =>
        @lib.CErrors::user_err(
          loc?=q.loc,
          @lib.str(
            "Cannot combine importing by categories and importing by names.",
          ),
        )
    }
  }
}

///|
/// [synterp_import export refl]
fn syn_synterp_import(
  export_ : ExportWithCats,
  refl : @list.List[(@library.Qualid, ImportFilterExpr)],
) -> (
  (@library.ExportFlag, @library.OpenFilter),
  @list.List[(@lib.CAst[@kernel.ModPath], ImportFilterExpr)],
) raise {
  if export_.1 is Some(_) {
    syn_check_no_filter_when_using_cats(refl)
  }
  let export_ = syn_export_with_filter(export_)
  let l = refl.map(x => {
    let (qid, f) = x
    (@lib.CAst::make(syn_synterp_import_mod(export_, qid, f), loc?=qid.loc), f)
  })
  (export_, l)
}

///|
/// The [List.fold_right] splitting the binders of an interactive module
/// (type) into the binders and the identifiers to import.
fn syn_split_binders(
  binders_ast : @list.List[ModuleBinder],
) -> (
  @list.List[(@list.List[Lident], ModuleAstInl)],
  @list.List[((@library.ExportFlag, @library.OpenFilter)?, String)],
) raise {
  let mut args = @list.List([])
  let mut argsexport = @list.List([])
  for b in binders_ast.rev() {
    let (export_, idl, ty) = b
    // OCaml evaluates the right component of the pair first
    let ex = idl.map(lid => {
      (
        match export_ {
          Some(e) => Some(syn_export_with_filter(e))
          None => None
        },
        lid.v,
      )
    })
    argsexport = ex.concat(argsexport)
    args = args.prepend((idl, ty))
  }
  (args, argsexport)
}

///|
/// The [List.map] rejecting imported functor arguments of a non
/// interactive module (type) definition or declaration.
fn syn_no_export_binders(
  binders_ast : @list.List[ModuleBinder],
  msg : String,
) -> @list.List[(@list.List[Lident], ModuleAstInl)] raise {
  binders_ast.map(b => {
    let (export_, idl, ty) = b
    if export_ is Some(_) {
      @lib.CErrors::user_err(@lib.str(msg))
    } else {
      (idl, ty)
    }
  })
}

///|
/// [synterp_define_module export lid binders_ast mty_ast_o mexpr_ast_l]
fn syn_synterp_define_module(
  export_ : ExportWithCats?,
  lid : Lident,
  binders_ast : @list.List[ModuleBinder],
  mty_ast_o : ModuleSignature[ModuleAstInl],
  mexpr_ast_l : @list.List[ModuleAstInl],
) -> (
  @library.LibExport,
  ModuleParamsExpr,
  @list.List[((@library.ExportFlag, @library.OpenFilter), @kernel.ModPath)],
  @list.List[ModuleEntry],
  ModuleSignature[ModuleEntry],
) raise {
  let id = lid.v
  if @library.Lib::sections_are_opened() {
    @lib.CErrors::user_err(
      @lib.str("Modules and Module Types are not allowed inside sections."),
    )
  }
  let export_ = match export_ {
    Some(e) => Some(syn_export_with_filter(e))
    None => None
  }
  match mexpr_ast_l {
    Empty => {
      let (binders_ast, argsexport) = syn_split_binders(binders_ast)
      let (_mp, args, sign) = DeclaremodsSynterp::start_module(
        export_, id, binders_ast, mty_ast_o,
      )
      let argsexports = argsexport.filter_map(x => {
        let (export_, id) = x
        match export_ {
          Some(export_) =>
            Some(
              (
                export_,
                syn_synterp_import_mod(
                  export_,
                  @library.qualid_of_ident(id),
                  ImportAll,
                ),
              ),
            )
          None => None
        }
      })
      (export_, args, argsexports, @list.List([]), sign)
    }
    More(_) => {
      let binders_ast = syn_no_export_binders(
        binders_ast, "Arguments of a functor definition can be imported only if the definition is interactive. Remove the \"Export\" and \"Import\" keywords from every functor argument.",
      )
      let (_mp, args, expr, sign) = DeclaremodsSynterp::declare_module(
        id, binders_ast, mty_ast_o, mexpr_ast_l,
      )
      match export_ {
        Some(ec) =>
          ignore(
            syn_synterp_import_mod(ec, @library.qualid_of_ident(id), ImportAll),
          )
        None => ()
      }
      (export_, args, @list.List([]), expr, sign)
    }
  }
}

///|
/// [synterp_declare_module_type_syntax lid binders_ast mty_sign mty_ast_l]
fn syn_synterp_declare_module_type_syntax(
  lid : Lident,
  binders_ast : @list.List[ModuleBinder],
  mty_sign : @list.List[ModuleAstInl],
  mty_ast_l : @list.List[ModuleAstInl],
) -> (
  ModuleParamsExpr,
  @list.List[((@library.ExportFlag, @library.OpenFilter), @kernel.ModPath)],
  @list.List[ModuleEntry],
  @list.List[ModuleEntry],
) raise {
  let loc = lid.loc
  let id = lid.v
  if @library.Lib::sections_are_opened() {
    @lib.CErrors::user_err(
      @lib.str("Modules and Module Types are not allowed inside sections."),
    )
  }
  match mty_ast_l {
    Empty => {
      let (binders_ast, argsexport) = syn_split_binders(binders_ast)
      let (_mp, args, sign) = DeclaremodsSynterp::start_modtype(
        id, binders_ast, mty_sign,
      )
      let argsexport = argsexport.filter_map(x => {
        let (export_, id) = x
        match export_ {
          Some(export_) =>
            Some(
              (
                export_,
                syn_synterp_import_mod(
                  export_,
                  @library.qualid_of_ident(loc?, id),
                  ImportAll,
                ),
              ),
            )
          None => None
        }
      })
      (args, argsexport, @list.List([]), sign)
    }
    More(_) => {
      let binders_ast = syn_no_export_binders(
        binders_ast, "Arguments of a functor definition can be imported only if the definition is interactive. Remove the \"Export\" and \"Import\" keywords from every functor argument.",
      )
      let (_mp, args, expr, sign) = DeclaremodsSynterp::declare_modtype(
        id, binders_ast, mty_sign, mty_ast_l,
      )
      (args, @list.List([]), expr, sign)
    }
  }
}

///|
/// [synterp_declare_module export lid binders_ast mty_ast]
fn syn_synterp_declare_module(
  export_ : ExportWithCats?,
  lid : Lident,
  binders_ast : @list.List[ModuleBinder],
  mty_ast : ModuleAstInl,
) -> (@kernel.ModPath, @library.LibExport, ModuleParamsExpr, ModuleEntry) raise {
  let id = lid.v
  let binders_ast = syn_no_export_binders(
    binders_ast, "Arguments of a functor declaration cannot be exported. Remove the \"Export\" and \"Import\" keywords from every functor argument.",
  )
  let (mp, args, expr, sign) = DeclaremodsSynterp::declare_module(
    id,
    binders_ast,
    Enforce(mty_ast),
    @list.List([]),
  )
  if !expr.is_empty() {
    abort("Synterp.synterp_declare_module: assertion failed")
  }
  let sign = match sign {
    Enforce(x) => x
    _ => abort("Synterp.synterp_declare_module: assertion failed")
  }
  let export_ = match export_ {
    Some(e) => Some(syn_export_with_filter(e))
    None => None
  }
  match export_ {
    Some(ec) =>
      ignore(
        syn_synterp_import_mod(ec, @library.qualid_of_ident(id), ImportAll),
      )
    None => ()
  }
  (mp, export_, args, sign)
}

///|
/// [synterp_include l]
fn syn_synterp_include(
  l : @list.List[ModuleAstInl],
) -> @list.List[ModuleExpr] raise {
  DeclaremodsSynterp::declare_include(l)
}

///|
/// [synterp_end_module export lid]
fn syn_synterp_end_module(
  export_ : @library.LibExport,
  lid : Lident,
) -> @kernel.ModPath? raise {
  let _ = DeclaremodsSynterp::end_module()
  match export_ {
    Some(ec) =>
      Some(
        syn_synterp_import_mod(
          ec,
          @library.qualid_of_ident(loc?=lid.loc, lid.v),
          ImportAll,
        ),
      )
    None => None
  }
}

///|
/// [synterp_end_section lid]
fn syn_synterp_end_section(lid : Lident) -> Unit raise {
  @interp.dump_end_section(
    loc?=lid.loc,
    @library.Lib::current_dirpath(true).to_string_ocaml(),
  )
  DeclaremodsSynterp::close_section()
}

///|
/// [synterp_end_segment lid]
fn syn_synterp_end_segment(lid : Lident) -> Unit raise {
  let ss = @library.LibSynterp::find_opening_node(loc?=lid.loc, lid.v)
  match ss {
    OpenedModule(false, export_, _, _) =>
      ignore(syn_synterp_end_module(export_, lid))
    OpenedModule(true, _, _, _) => ignore(DeclaremodsSynterp::end_modtype())
    OpenedSection(_) => syn_synterp_end_section(lid)
    _ => abort("Synterp.synterp_end_segment: assertion failed")
  }
}

///|
/// [err_unmapped_library ?from qid]
fn syn_err_unmapped_library(
  from? : @kernel.DirPath,
  qid : @library.Qualid,
) -> @lib.Pp {
  let prefix = match from {
    None => @lib.mt()
    Some(from) => @lib.str(" with prefix ") + from.print()
  }
  @lib.strbrk("Cannot find a physical path bound to logical path ") +
  @library.pr_qualid(qid) +
  prefix +
  @lib.str(".")
}

///|
/// [err_notfound_library ?from qid]
fn syn_err_notfound_library(
  from? : @kernel.DirPath,
  qid : @library.Qualid,
) -> @lib.Pp {
  let prefix = match from {
    None => @lib.mt()
    Some(from) => @lib.str(" with prefix ") + from.print()
  }
  let bonus = if load_vos_libraries.val {
    @lib.mt()
  } else {
    @lib.str(" (while searching for a .vos file)")
  }
  @lib.strbrk("Unable to locate library ") +
  @library.pr_qualid(qid) +
  prefix +
  bonus +
  @lib.str(".")
}

///|
/// [Synterp.UnmappedLibrary]
pub(all) suberror UnmappedLibrary {
  UnmappedLibrary(@kernel.DirPath?, @library.Qualid)
}

///|
/// [Synterp.NotFoundLibrary]
pub(all) suberror NotFoundLibrary {
  NotFoundLibrary(@kernel.DirPath?, @library.Qualid)
}

///|
fn init {
  @lib.CErrors::register_handler(e => {
    match e {
      UnmappedLibrary(from, qid) => Some(syn_err_unmapped_library(from?, qid))
      NotFoundLibrary(from, qid) => Some(syn_err_notfound_library(from?, qid))
      _ => None
    }
  })
}

///|
/// [warn_deprecated_from_Coq]
let syn_warn_deprecated_from_coq : @lib.WarnMsg[@library.Qualid] = @lib.CWarnings::create(
  name="deprecated-from-Coq",
  category=@lib.Deprecation::get_generic_cat("9.0"),
  quickfix=(loc, qid) => [@lib.Quickfix::make(loc~, @library.pr_qualid(qid))],
  _ => @lib.strbrk("\"From Coq\" has been replaced by \"From Stdlib\"."),
)

///|
/// [deprecated_Coq from qidl]: replace [Coq] by [Stdlib] (or [Corelib])
/// in [From Coq Require ...] / [Require Coq.X], with a warning.
fn syn_deprecated_coq(
  from : @library.Qualid?,
  qidl : @list.List[(@library.Qualid, ImportFilterExpr)],
) -> (@library.Qualid?, @list.List[(@library.Qualid, ImportFilterExpr)]) raise {
  let coq_id = "Coq"
  let stdlib_id = {
    // temporary hack to enable HoTT and UniMath to compile with rocq-core
    let qid2idl = (qid : @library.Qualid) => {
      let (p, id) = @library.repr_qualid(qid)
      let l = p.ids.copy()
      l.push(id)
      l
    }
    let from_l = match from {
      None => []
      Some(from) => qid2idl(from)
    }
    let qidl = qidl.map(x => from_l + qid2idl(x.0))
    let ids1 = ["Init", "Setoids", "Ltac"]
    let in_rocq = (idl : Array[String]) => {
      idl.length() >= 2 && idl[0] == coq_id && ids1.contains(idl[1])
    }
    if qidl.iter().all(in_rocq) {
      "Corelib"
    } else {
      "Stdlib"
    }
  }
  let repl_id = (id : String) => {
    if id == coq_id {
      (true, stdlib_id)
    } else {
      (false, id)
    }
  }
  let repl_coq_qid = (qid : @library.Qualid) => {
    let (p, id) = @library.repr_qualid(qid)
    let (warn, p, id) = if p.is_empty() {
      let (w, id) = repl_id(id)
      (w, p, id)
    } else {
      // [List.rev (DirPath.repr p)]: the outermost identifier first
      let ids = p.ids.copy()
      let (w, id0) = repl_id(ids[0])
      ids[0] = id0
      (w, @kernel.DirPath::make(ids), id)
    }
    let qid1 = @library.make_qualid(loc?=qid.loc, p, id)
    let warn = if warn { Some(qid1) } else { None }
    (warn, @library.make_qualid(loc?=qid.loc, p, id))
  }
  let (warn, from, qidl) = match from {
    Some(from) => {
      let (w, from) = repl_coq_qid(from)
      (w, Some(from), qidl)
    }
    None => {
      let mut w : @library.Qualid? = None
      let qidl = qidl.map(x => {
        let (qid, fe) = x
        let (w1, qid) = repl_coq_qid(qid)
        // [Option.append w w']
        if w is None {
          w = w1
        }
        (qid, fe)
      })
      (w, from, qidl)
    }
  }
  match warn {
    Some(qid) => syn_warn_deprecated_from_coq.warn(qid, loc?=qid.loc)
    None => ()
  }
  (from, qidl)
}

///|
/// [Synterp.synterp_require ~intern from export qidl]: the syntactic
/// interpretation phase of [Require] commands.
pub fn synterp_require(
  intern~ : LibraryIntern,
  from : @library.Qualid?,
  export_ : ExportWithCats?,
  qidl : @list.List[(@library.Qualid, ImportFilterExpr)],
) -> (@list.List[LibraryT], @list.List[@kernel.DirPath]) raise {
  let (from, qidl) = syn_deprecated_coq(from, qidl)
  let root = match from {
    None => None
    Some(from) => {
      let (hd, tl) = @library.repr_qualid(from)
      Some(@library.add_dirpath_suffix(hd, tl))
    }
  }
  let locate = (x : (@library.Qualid, ImportFilterExpr)) => {
    let qid = x.0
    match locate_qualified_library(root?, qid) {
      Ok((dir, _)) => (qid.loc, dir)
      Err(LibUnmappedDir) =>
        @lib.Loc::raise_with_loc(loc?=qid.loc, UnmappedLibrary(root, qid))
      Err(LibNotFound) =>
        @lib.Loc::raise_with_loc(loc?=qid.loc, NotFoundLibrary(root, qid))
    }
  }
  let modrefl = qidl.map(locate)
  // [Coq_config.gc_ramp_up]
  let filenames = Library::require_library_syntax_from_dirpath(intern~, modrefl)
  match export_ {
    Some((export_, cats)) => {
      let cats = syn_synterp_import_cats(cats)
      for p in modrefl.zip(qidl) {
        let ((_, m), (_, f)) = p
        syn_import_module_syntax_with_filter(export_~, cats, MPfile(m), f)
      }
    }
    None => ()
  }
  (filenames, modrefl.map(x => x.1))
}

// ---------------------------------------------------------------------------
// Auxiliary file management

///|
/// [Util.is_letter] / [Util.is_digit] / ['_']: the characters of a macro
/// name.
fn syn_is_atom_char(c : Char) -> Bool {
  (c >= 'a' && c <= 'z') ||
  (c >= 'A' && c <= 'Z') ||
  (c >= '0' && c <= '9') ||
  c == '_'
}

///|
/// [Envars.getenv_else s dft]
fn syn_getenv_else(s : String, dft : () -> String) -> String {
  match @env.get_env_var(s) {
    Some(v) => v
    None => dft()
  }
}

///|
/// [Envars.home ~warn]
fn syn_home(warn~ : (String) -> Unit) -> String {
  syn_getenv_else("HOME", () => {
    match (@env.get_env_var("HOMEDRIVE"), @env.get_env_var("HOMEPATH")) {
      (Some(d), Some(p)) => d + p
      _ =>
        syn_getenv_else("USERPROFILE", () => {
          warn("Cannot determine user home directory, using '.' .")
          sys_current_dir_name
        })
    }
  })
}

///|
/// [Envars.expand_path_macros ~warn s] (see the header).
fn syn_expand_path_macros(
  warn~ : (String) -> Unit,
  s : String,
) -> String raise @library.NotFound {
  let expand_atom = (s : String, i : Int32) => {
    let mut i = i
    while i < s.length() && syn_is_atom_char(s[i].unsafe_to_char()) {
      i = i + 1
    }
    i
  }
  let mut s = s
  let mut i = 0
  while i != s.length() {
    let l = s.length()
    let c = s[i].unsafe_to_char()
    if c == '$' {
      let n = expand_atom(s, i + 1)
      let name = s.unsafe_substring(start=i + 1, end=n)
      // [safe_getenv warn name]
      let v = syn_getenv_else(name, () => {
        warn(
          "Environment variable " + name + " not found: using '$" + name + "' .",
        )
        "$" + name
      })
      s = s.unsafe_substring(start=0, end=i) +
        v +
        s.unsafe_substring(start=n, end=l)
      i = i + v.length()
    } else if c == '~' && i == 0 {
      let n = expand_atom(s, i + 1)
      let v = if n == i + 1 {
        syn_home(warn~)
      } else {
        // [(Unix.getpwnam user).pw_dir]: no user database
        raise @library.NotFound
      }
      s = v + s.unsafe_substring(start=n, end=l)
      i = v.length()
    } else {
      i = i + 1
    }
  }
  s
}

///|
/// [expand filename]
fn syn_expand(filename : String) -> String raise {
  syn_expand_path_macros(
    warn=x => @lib.Feedback::msg_warning(@lib.str(x)),
    filename,
  )
}

///|
/// [synterp_declare_ml_module ~local l]
fn syn_synterp_declare_ml_module(
  local_~ : Bool?,
  l : @list.List[String],
) -> InterpFun raise {
  let local_ = local_.unwrap_or(false)
  Mltop::declare_ml_modules(local_, l)
}

///|
/// [warn_chdir]
let syn_warn_chdir : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="change-dir-deprecated",
  category=@lib.Deprecation::get_generic_cat("8.20"),
  _ => {
    @lib.strbrk("Command \"Cd\" is deprecated.") +
    @lib.spc() +
    @lib.strbrk(
      "Use command-line \"-output-directory dir\" instead, or, alternatively, ",
    ) +
    @lib.strbrk("for extraction, \"Set Extraction Output Directory\".")
  },
)

///|
/// [synterp_chdir]
fn syn_synterp_chdir(s : String?) -> Unit raise {
  match s {
    None => @lib.Feedback::msg_notice(@lib.str((get_file_system().getcwd)()))
    Some(path) => {
      syn_warn_chdir.warn(())
      (get_file_system().chdir)(syn_expand(path)) catch {
        // Cd is typically used to control the output directory of
        // extraction. A failed Cd could lead to overwriting .ml files so
        // we make it an error.
        SysError(err) => @lib.CErrors::user_err(@lib.str("Cd failed: " + err))
        e => raise e
      }
      @lib.Flags::if_verbose(
        x => @lib.Feedback::msg_info(x),
        @lib.str((get_file_system().getcwd)()),
      )
    }
  }
}

///|
/// [synterp_extra_dep ?loc from file id]: external dependencies.
fn syn_synterp_extra_dep(
  loc? : @lib.Loc,
  from : @library.Qualid,
  file : String,
  id : String?,
) -> Unit raise {
  if @library.Lib::sections_are_opened() {
    @lib.CErrors::user_err(
      loc?,
      @lib.str("Extra Dependencies cannot be declared inside sections."),
    )
  }
  let (hd, tl) = @library.repr_qualid(from)
  let from = @library.add_dirpath_suffix(hd, tl)
  declare_extra_dep(loc?, from_=from, file~, id)
}

///|
/// [synterp_begin_section ~poly lid]
fn syn_synterp_begin_section(poly~ : Bool, lid : Lident) -> Unit raise {
  @interp.dump_definition(lid, true, "sec")
  @library.LibSynterp::open_section(lid.v)
  // If there was no polymorphism attribute this just sets the option to
  // its current value ie noop.
  @library.set_bool_option_value_gen(
    stage=Synterp,
    locality=OptLocal,
    ["Universe", "Polymorphism"],
    poly,
  )
}

///|
/// [with_synterp_state]
fn syn_with_synterp_state() -> WithLocalState[Unit, VernacstateSynterp] {
  WithLocalState::new((_, f) => {
    let st = VernacstateSynterp::freeze()
    f()
    let transient_st = VernacstateSynterp::freeze()
    VernacstateSynterp::unfreeze(st)
    transient_st
  })
}

///|
/// [open_utf8_file_in fname] (see the header).
let syn_source_file_reader : Ref[(String) -> String raise] = Ref(_ => {
  abort(
    "Synterp: no file system installed (open_in); use @vernac.set_source_file_reader",
  )
})

///|
/// Install the function reading the contents of a source file (used by
/// [Load]).
pub fn set_source_file_reader(f : (String) -> String raise) -> Unit {
  syn_source_file_reader.val = f
}

///|
/// [synterp ~intern ?loc ~atts v]
fn syn_synterp(
  intern~ : LibraryIntern,
  loc? : @lib.Loc,
  atts~ : VernacFlags,
  v : VernacExpr,
) -> VernacEntry raise {
  match v {
    VernacSynterp(v0) => {
      let e = match v0 {
        VernacReservedNotation(infix, sl) => {
          with_module_locality(atts~, module_local => {
            syn_synterp_reserved_notation(module_local~, infix~, sl)
          })
          EVernacNoop
        }
        VernacNotation(infix, ntn_decl) => {
          let (local_, user_warns) = Attributes::parse(
            Attributes::combine(module_locality, attr_user_warns),
            atts,
          )
          let decl = add_notation_syntax(local_~, infix~, user_warns, ntn_decl)
          EVernacNotation(local_~, decl~)
        }
        VernacDeclareCustomEntry(s) => {
          with_module_locality(atts~, module_local => {
            syn_synterp_custom_entry(module_local~, s)
          })
          EVernacNoop
        }
        VernacDefineModule(export_, lid, bl, mtys, mexprl) => {
          let (export_, args, argsexport, expr, sign) = syn_synterp_define_module(
            export_, lid, bl, mtys, mexprl,
          )
          EVernacDefineModule(export_, lid, args, argsexport, sign, expr)
        }
        VernacDeclareModuleType(lid, bl, mtys, mtyo) => {
          let (args, argsexport, expr, sign) = syn_synterp_declare_module_type_syntax(
            lid, bl, mtys, mtyo,
          )
          EVernacDeclareModuleType(lid, args, argsexport, sign, expr)
        }
        VernacDeclareModule(export_, lid, bl, mtyo) => {
          let (_mp, export_, args, sign) = syn_synterp_declare_module(
            export_, lid, bl, mtyo,
          )
          EVernacDeclareModule(export_, lid, args, sign)
        }
        VernacInclude(in_asts) => EVernacInclude(syn_synterp_include(in_asts))
        VernacBeginSection(lid) => {
          syn_synterp_begin_section(poly=only_polymorphism(atts), lid)
          EVernacBeginSection(lid)
        }
        VernacEndSegment(lid) => {
          syn_synterp_end_segment(lid)
          EVernacEndSegment(lid)
        }
        VernacRequire(from, export_, qidl) => {
          let (needed, modrefl) = synterp_require(intern~, from, export_, qidl)
          EVernacRequire(needed, modrefl, export_, qidl)
        }
        VernacImport(export_, qidl) => {
          let (export_, mpl) = syn_synterp_import(export_, qidl)
          EVernacImport(export_, mpl)
        }
        VernacDeclareMLModule(l) => {
          let f = with_locality(atts~, local_ => {
            syn_synterp_declare_ml_module(local_~, l)
          })
          EVernacDeclareMLModule(f)
        }
        VernacChdir(s) => {
          Attributes::unsupported_attributes(atts)
          syn_synterp_chdir(s)
          EVernacNoop
        }
        VernacExtraDependency(from, file, id) => {
          Attributes::unsupported_attributes(atts)
          syn_synterp_extra_dep(loc?, from, file, id)
          EVernacNoop
        }
        VernacSetOption(export_, key, value) => {
          let atts = if export_ {
            syn_warn_legacy_export_set.warn((), loc?)
            atts.prepend(@lib.CAst::make(("export", VernacFlagEmpty), loc?))
          } else {
            atts
          }
          let locality = Attributes::parse(attr_option_locality, atts)
          vernac_set_option(locality~, stage=Synterp, key, value)
          EVernacSetOption(export_~, key~, value~)
        }
        VernacProofMode(_) => {
          Attributes::unsupported_attributes(atts)
          EVernacNoop
        }
        VernacLoad(verbosely, fname) => {
          Attributes::unsupported_attributes(atts)
          syn_synterp_load(intern~, verbosely, fname)
        }
        VernacExtend(opn, args) => {
          let f = Vernacextend::type_vernac(opn, args, loc?, atts~)()
          EVernacExtend(f)
        }
      }
      VernacSynterp(e)
    }
    VernacSynPure(x) => VernacSynPure(x)
  }
}

///|
/// [synterp_load ~intern verbosely fname]
fn syn_synterp_load(
  intern~ : LibraryIntern,
  verbosely : Bool,
  fname : String,
) -> SynterpEntry raise {
  let fname = syn_expand_path_macros(
    warn=x => @lib.Feedback::msg_warning(@lib.str(x)),
    fname,
  )
  // [CUnix.make_suffix fname ".v"]
  let fname = if fname.has_suffix(".v") { fname } else { fname + ".v" }
  let input = {
    let longfname = locate_file(fname)
    let contents = (syn_source_file_reader.val)(longfname)
    // [open_utf8_file_in]: skip a byte order mark
    let contents = if contents.has_prefix("\u{FEFF}") {
      contents.unsafe_substring(start=1, end=contents.length())
    } else {
      contents
    }
    @parsing.Procq::parsable_make(
      loc=@lib.Loc::initial(InFile(dirpath=None, file=longfname)),
      @gramlib.Stream::of_string(contents),
    )
  }
  // Parsing loop
  let parse_sentence = (proof_mode : ProofMode?) => {
    @parsing.Procq::entry_parse(main_entry(proof_mode), input)
  }
  let proof_mode = Some(Synterp::get_default_proof_mode())
  let entries : Array[(VernacControlEntry, VernacstateSynterp)] = []
  while parse_sentence(proof_mode) is Some(cmd) {
    let entry = if verbosely {
      @lib.Flags::verbosely(c => synterp_control(intern~, c), cmd)
    } else {
      @lib.Flags::silently(c => synterp_control(intern~, c), cmd)
    }
    let st = VernacstateSynterp::freeze()
    entries.push((entry, st))
  }
  EVernacLoad(verbosely, @list.List(entries))
}

///|
/// [synterp_control ~intern cmd] (without the [in_synterp_phase] flag)
fn syn_synterp_control(
  intern~ : LibraryIntern,
  cmd : VernacControl,
) -> VernacControlEntry raise {
  let loc = cmd.loc
  let cmd = cmd.v
  let fn_ = (expr : VernacExpr) => {
    with_generic_atts(check=true, cmd.attrs, atts => {
      syn_synterp(intern~, loc?, atts~, expr)
    })
  }
  let (control, expr) = under_control(
    loc~,
    with_local_state=syn_with_synterp_state(),
    from_syntax(cmd.control),
    noop=VernacSynterp(EVernacNoop),
    () => fn_(cmd.expr),
  )
  @lib.CAst::make({ expr, control, attrs: cmd.attrs, }, loc?)
}

///|
/// [Synterp.synterp_control ~intern cmd]: the main entry point of the
/// syntactic interpretation phase.
pub fn synterp_control(
  intern~ : LibraryIntern,
  cmd : VernacControl,
) -> VernacControlEntry raise {
  @lib.Flags::with_modified_ref(
    @lib.in_synterp_phase,
    _ => Some(true),
    c => syn_synterp_control(intern~, c),
    cmd,
  )
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(syn_warn_legacy_export_set)
  @clib.keep_alive(syn_warn_deprecated_from_coq)
  @clib.keep_alive(syn_warn_chdir)
}
