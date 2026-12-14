// Port of vernac/vernacentries.ml, lines 1462-2295 (third part; the first
// two parts are vernacentries.mbt and vernacentries_part2.mbt): modules
// (Import with filters, Module/Module Type/End), sections, Require,
// coercions, type classes, hints, abbreviations, Reserve, Generalizable,
// the options declared by Vernacentries, Strategy/Opaque/Transparent,
// Check/Eval/Compute, Declare Reduction, About on hypotheses and
// Print Debug Delta. The fourth part (vernacentries_part4.mbt) has Print,
// Search, Locate, Register, proof management and [translate_vernac].
//
// Deviations:
// - The options "Dump Bytecode" and "Dump Lambda" read and write the debug
//   flags of the VM compiler (Vmbytegen, Vmlambda), which is not ported
//   (see PORTING.md): they are declared on plain flags, so that the keys and
//   their deprecation warnings exist.
// - [Coq_config.gc_ramp_up] (GC tuning around Require) is the identity.
// - [Not_found] raised by [Nametab.extended_global_of_path],
//   [Global.lookup_module] and [Nametab.locate_module(type)] is
//   [@library.NotFound]; [assert false] aborts.
// - [Proof.unfocus command_focus p ()]: the MoonBit [Proof::unfocus] has no
//   unit focus-information argument.
// - The exception [NoHyp] local to [print_about_hyp_globs] is the private
//   suberror [VeNoHyp].

// ---------------------------------------------------------------------------
// Modules
// ---------------------------------------------------------------------------

///|
let ve_warn_not_importable : @lib.WarnMsg[@kernel.KerName] = @lib.CWarnings::create(
  name="not-importable",
  c => {
    let pc = @printing.pr_constant(@library.Global::env(), c) catch {
      _ => abort("Printer.pr_constant: Not_found")
    }
    @lib.str("Cannot import local constant ") +
    pc +
    @lib.str(", it will be ignored.")
  },
)

///|
fn ve_importable_extended_global_of_path(
  loc? : @lib.Loc,
  path : @library.FullPath,
) -> @library.ExtendedGlobalReference? raise {
  match @library.Nametab::extended_global_of_path(path) {
    TrueGlobal(ConstRef(c)) as ref_ =>
      if is_local_constant(c) {
        ve_warn_not_importable.warn(c, loc?)
        None
      } else {
        Some(ref_)
      }
    ref_ => Some(ref_)
  }
}

///|
/// [add_subnames_of] (the unused argument [n] of upstream is dropped).
fn ve_add_subnames_of(
  loc? : @lib.Loc,
  len : Int32,
  ns : @list.List[(Int32, @library.ExtendedGlobalReference)],
  full_n : @library.FullPath,
  ref_ : @library.ExtendedGlobalReference,
) -> @list.List[(Int32, @library.ExtendedGlobalReference)] raise {
  match ref_ {
    Abbrev(_) | TrueGlobal(ConstRef(_) | ConstructRef(_) | VarRef(_)) =>
      @lib.user_err(
        loc?,
        @lib.str("Only inductive types can be used with Import (...)."),
      )
    TrueGlobal(IndRef(ind)) => {
      let path_prefix = @library.path_pop_suffix(full_n)
      let mib = @library.Global::lookup_mind(ind.mind)
      let mip = mib.mind_packets[ind.idx]
      let mut ns = ns.prepend((len, TrueGlobal(IndRef(ind))))
      for j in 0..<mip.mind_consnames.length() {
        ns = ns.prepend((len, TrueGlobal(ConstructRef({ ind, idx: j + 1, }))))
      }
      let suffixes = []
      for q in @engine.quality_or_set_all_constants {
        suffixes.push(@tactics.elimination_suffix(q))
      }
      for s in suffixes {
        let n_elim = mip.mind_typename + s
        try
          ve_importable_extended_global_of_path(
            loc?,
            @library.add_path_suffix(path_prefix, n_elim),
          )
        catch {
          @library.NotFound => ()
          e => raise e
        } noraise {
          None => ()
          Some(ref_) => ns = ns.prepend((len, ref_))
        }
      }
      ns
    }
  }
}

///|
fn ve_interp_names(
  m : @kernel.ModPath,
  ns : @list.List[(@library.Qualid, Bool)],
) -> @list.List[(Int32, @library.ExtendedGlobalReference)] raise {
  let dp_m = @library.Nametab::path_of_module(m)
  let mut acc : @list.List[(Int32, @library.ExtendedGlobalReference)] = List([])
  for x in ns {
    let (n, etc) = x
    let (dp_n, id) = @library.repr_qualid(n)
    let len = dp_n.ids.length()
    let full_n = @library.add_path_suffix(@library.append_path(dp_m, dp_n), id)
    let ref_ = ve_importable_extended_global_of_path(loc?=n.loc, full_n) catch {
      @library.NotFound => {
        let pm = @library.pr_qualid(
          @library.Nametab::shortest_qualid_of_module(m),
        )
        @lib.user_err(
          loc?=n.loc,
          @lib.str("Cannot find name ") +
          @library.pr_qualid(n) +
          @lib.spc() +
          @lib.str("in module ") +
          pm +
          @lib.str("."),
        )
      }
      e => raise e
    }
    // TODO dumpglob?
    match ref_ {
      Some(ref_) => {
        let ns1 = acc.prepend((len, ref_))
        acc = if etc {
          ve_add_subnames_of(loc?=n.loc, len, ns1, full_n, ref_)
        } else {
          ns1
        }
      }
      None => ()
    }
  }
  acc
}

///|
fn ve_cache_name(x : (Int32, @library.ExtendedGlobalReference)) -> Unit raise {
  let (len, n) = x
  match n {
    Abbrev(kn) =>
      @interp.Abbreviation::import_(
        len + 1,
        @library.Nametab::path_of_abbreviation(kn),
        kn,
      )
    TrueGlobal(VarRef(_)) => abort("Vernacentries.cache_name: assertion failed")
    // Can happen through functor application
    TrueGlobal(ConstRef(c)) if is_local_constant(c) =>
      ve_warn_not_importable.warn(c)
    TrueGlobal(gr) =>
      @library.Nametab::push(
        Exactly(len + 1),
        @library.Nametab::path_of_global(gr),
        gr,
      )
  }
}

///|
fn ve_cache_names(
  ns : @list.List[(Int32, @library.ExtendedGlobalReference)],
) -> Unit raise {
  for n in ns {
    ve_cache_name(n)
  }
}

///|
fn ve_subst_names(
  subst : @kernel.Substitution,
  ns : @list.List[(Int32, @library.ExtendedGlobalReference)],
) -> @list.List[(Int32, @library.ExtendedGlobalReference)] {
  ns.map(x => (x.0, @library.subst_extended_reference(subst, x.1)))
}

///|
/// [inExportNames]
let ve_in_export_names : (@list.List[(Int32, @library.ExtendedGlobalReference)]) -> @clib.Dyn = @library.declare_object(
  @library.global_object(
    "EXPORTNAMES",
    cache=ns => ve_cache_names(ns),
    subst=Some((subst, ns) => ve_subst_names(subst, ns)),
    discharge=x => Some(x),
  ),
)

///|
fn ve_import_names(
  export_ : @library.ExportFlag,
  m : @kernel.ModPath,
  ns : @list.List[(@library.Qualid, Bool)],
) -> Unit raise {
  let ns = ve_interp_names(m, ns)
  match export_ {
    Export => @library.Lib::add_leaf(ve_in_export_names(ns))
    Import => ve_cache_names(ns)
  }
}

///|
fn ve_interp_import_cats(cats : ImportCategories?) -> @library.OpenFilter raise {
  match cats {
    None => @library.unfiltered
    Some(cats) =>
      @library.make_filter(finite=!cats.negative, cats.import_cats.to_array())
  }
}

///|
/// Assumes cats is irrelevant if f is ImportNames
fn ve_import_module_with_filter(
  export_ : @library.ExportFlag,
  cats : @library.OpenFilter,
  m : @kernel.ModPath,
  f : ImportFilterExpr,
) -> Unit raise {
  match f {
    ImportAll => DeclaremodsInterp::import_module(cats, export_flag=export_, m)
    ImportNames(ns) => ve_import_names(export_, m, ns)
  }
}

///|
fn ve_check_no_filter_when_using_cats(
  l : @list.List[(@library.Qualid, ImportFilterExpr)],
) -> Unit raise {
  for x in l {
    match x {
      (_, ImportAll) => ()
      (q, ImportNames(_)) =>
        @lib.user_err(
          loc?=q.loc,
          @lib.str(
            "Cannot combine importing by categories and importing by names.",
          ),
        )
    }
  }
}

///|
/// [vernac_import (export, cats) mpl]
pub fn vernac_import(
  export_cats : (@library.ExportFlag, @library.OpenFilter),
  mpl : @list.List[(@lib.CAst[@kernel.ModPath], ImportFilterExpr)],
) -> Unit raise {
  let (export_, cats) = export_cats
  for x in mpl {
    let (cmp, f) = x
    let mp = cmp.v
    let loc = cmp.loc
    let body = () => {
      @interp.dump_modref(loc?, mp, "mod")
      let mb = @library.Global::lookup_module(mp)
      if @kernel.mod_type(mb) is MoreFunctor(_, _, _) {
        @lib.user_err(
          loc?,
          @lib.str("Cannot import functor ") +
          @lib.str(mp.to_string()) +
          @lib.str("."),
        )
      }
      ve_import_module_with_filter(export_, cats, mp, f)
    }
    body() catch {
      @library.NotFound =>
        @lib.user_err(
          loc?,
          @lib.str("Cannot find module ") +
          @lib.str(mp.to_string()) +
          @lib.str("."),
        )
      e => raise e
    }
  }
}

///|
fn ve_if_verbose_msg_info(pp : @lib.Pp) -> Unit {
  @lib.Flags::if_verbose(pp => @lib.Feedback::msg_info(pp), pp)
}

///|
/// [vernac_declare_module]
fn ve_vernac_declare_module(
  export_ : @library.LibExport,
  lid : Lident,
  binders_ast : ModuleParamsExpr,
  mty_ast : ModuleExpr,
) -> Unit raise {
  let loc = lid.loc
  let id = lid.v
  // We check the state of the system (in section, in module type)
  // and what module information is supplied
  if @library.Lib::sections_are_opened() {
    @lib.user_err(
      @lib.str("Modules and Module Types are not allowed inside sections."),
    )
  }
  let mp = DeclaremodsInterp::declare_module(
    id,
    binders_ast,
    Enforce(mty_ast),
    List([]),
  )
  if !@library.Lib::is_modtype_strict() {
    @lib.Feedback::feedback(AddedAxiom)
  }
  @interp.dump_moddef(loc?, mp, "mod")
  ve_if_verbose_msg_info(
    @lib.str("Module ") + @lib.str(id) + @lib.str(" is declared"),
  )
  match export_ {
    Some(export_) =>
      vernac_import(
        export_,
        @list.singleton((@lib.CAst::make(loc?, mp), ImportAll)),
      )
    None => ()
  }
}

///|
/// [vernac_define_module]
fn ve_vernac_define_module(
  export_ : @library.LibExport,
  lid : Lident,
  binders_ast : ModuleParamsExpr,
  argsexport : @list.List[
    ((@library.ExportFlag, @library.OpenFilter), @kernel.ModPath),
  ],
  mty_ast_o : ModuleSignature[ModuleExpr],
  mexpr_ast_l : @list.List[ModuleExpr],
) -> Unit raise {
  let loc = lid.loc
  let id = lid.v
  // We check the state of the system (in section, in module type)
  // and what module information is supplied
  if @library.Lib::sections_are_opened() {
    @lib.user_err(
      @lib.str("Modules and Module Types are not allowed inside sections."),
    )
  }
  match mexpr_ast_l {
    Empty => {
      let mp = DeclaremodsInterp::start_module(
        export_, id, binders_ast, mty_ast_o,
      )
      @interp.dump_moddef(loc?, mp, "mod")
      ve_if_verbose_msg_info(
        @lib.str("Interactive Module ") + @lib.str(id) + @lib.str(" started"),
      )
      for x in argsexport {
        let (export_, mp) = x
        vernac_import(
          export_,
          @list.singleton((@lib.CAst::make(mp), ImportAll)),
        )
      }
    }
    More(_, tail=_) => {
      let mp = DeclaremodsInterp::declare_module(
        id, binders_ast, mty_ast_o, mexpr_ast_l,
      )
      @interp.dump_moddef(loc?, mp, "mod")
      ve_if_verbose_msg_info(
        @lib.str("Module ") + @lib.str(id) + @lib.str(" is defined"),
      )
      match export_ {
        Some(export_) =>
          vernac_import(
            export_,
            @list.singleton((@lib.CAst::make(loc?, mp), ImportAll)),
          )
        None => ()
      }
    }
  }
}

///|
/// [vernac_end_module]
fn ve_vernac_end_module(
  export_ : @library.LibExport,
  lid : Lident,
) -> Unit raise {
  let mp = DeclaremodsInterp::end_module()
  @interp.dump_modref(loc?=lid.loc, mp, "mod")
  ve_if_verbose_msg_info(
    @lib.str("Module ") + @lib.str(lid.v) + @lib.str(" is defined"),
  )
  match export_ {
    Some((export_, filter)) =>
      DeclaremodsInterp::import_module(filter, export_flag=export_, mp)
    None => ()
  }
}

///|
/// [vernac_declare_module_type]
fn ve_vernac_declare_module_type(
  lid : Lident,
  binders_ast : ModuleParamsExpr,
  argsexport : @list.List[
    ((@library.ExportFlag, @library.OpenFilter), @kernel.ModPath),
  ],
  mty_sign : @list.List[ModuleExpr],
  mty_ast_l : @list.List[ModuleExpr],
) -> Unit raise {
  let loc = lid.loc
  let id = lid.v
  if @library.Lib::sections_are_opened() {
    @lib.user_err(
      @lib.str("Modules and Module Types are not allowed inside sections."),
    )
  }
  match mty_ast_l {
    Empty => {
      let mp = DeclaremodsInterp::start_modtype(id, binders_ast, mty_sign)
      @interp.dump_moddef(loc?, mp, "modtype")
      ve_if_verbose_msg_info(
        @lib.str("Interactive Module Type ") +
        @lib.str(id) +
        @lib.str(" started"),
      )
      for x in argsexport {
        let (export_, mp) = x
        vernac_import(
          export_,
          @list.singleton((@lib.CAst::make(loc?, mp), ImportAll)),
        )
      }
    }
    More(_, tail=_) => {
      let mp = DeclaremodsInterp::declare_modtype(
        id, binders_ast, mty_sign, mty_ast_l,
      )
      @interp.dump_moddef(loc?, mp, "modtype")
      ve_if_verbose_msg_info(
        @lib.str("Module Type ") + @lib.str(id) + @lib.str(" is defined"),
      )
    }
  }
}

///|
/// [vernac_end_modtype]
fn ve_vernac_end_modtype(lid : Lident) -> Unit raise {
  let mp = DeclaremodsInterp::end_modtype()
  @interp.dump_modref(loc?=lid.loc, mp, "modtype")
  ve_if_verbose_msg_info(
    @lib.str("Module Type ") + @lib.str(lid.v) + @lib.str(" is defined"),
  )
}

///|
/// [vernac_include]
fn ve_vernac_include(l : @list.List[ModuleExpr]) -> Unit raise {
  DeclaremodsInterp::declare_include(l)
}

// ---------------------------------------------------------------------------
// Gallina extensions: sections
// ---------------------------------------------------------------------------

///|
/// [vernac_begin_section]
fn ve_vernac_begin_section(lid : Lident) -> Unit raise {
  @library.LibInterp::open_section(lid.v)
}

///|
/// [vernac_end_section]
fn ve_vernac_end_section(_lid : Lident) -> Unit raise {
  DeclaremodsInterp::close_section()
}

///|
/// [vernac_name_sec_hyp]
fn ve_vernac_name_sec_hyp(lid : Lident, set : SectionSubsetExpr) -> Unit raise {
  ProofUsing::name_set(lid.v, set)
}

///|
/// Dispatcher of the "End" command
fn[S] ve_msg_of_subsection(ss : @library.Node[S], id : String) -> @lib.Pp {
  let kind = match ss {
    OpenedModule(false, _, _, _) => "module"
    OpenedModule(true, _, _, _) => "module type"
    OpenedSection(_) => "section"
    _ => "unknown"
  }
  @lib.str(kind) + @lib.spc() + @lib.str(id)
}

///|
/// [vernac_end_segment ~pm ~proof lid]
fn ve_vernac_end_segment_core(
  pm~ : OblState,
  proof~ : DeclareProof?,
  lid : Lident,
) -> Unit raise {
  let id = lid.v
  let ss = @library.LibInterp::find_opening_node(loc?=lid.loc, id)
  let what_for = ve_msg_of_subsection(ss, lid.v)
  if proof is Some(_) {
    @lib.user_err(@lib.str("Command not supported (Open proofs remain)"))
  }
  Obls::check_solved_obligations(pm~, what_for~)
  match ss {
    OpenedModule(false, export_, _, _) => ve_vernac_end_module(export_, lid)
    OpenedModule(true, _, _, _) => ve_vernac_end_modtype(lid)
    OpenedSection(_) => ve_vernac_end_section(lid)
    _ => abort("Vernacentries.vernac_end_segment: assertion failed")
  }
}

///|
/// [vernac_end_segment lid] (the typed vernac)
fn ve_vernac_end_segment(lid : Lident) -> TypedVernac {
  Vernactypes::typed_vernac(
    {
      prog: Prog::pop(),
      proof: VernactypesProof::read_opt(),
      opaque_access: OpaqueAccess::ignore(),
    },
    st => {
      ve_vernac_end_segment_core(pm=st.prog, proof=st.proof, lid)
      no_state
    },
  )
}

///|
/// [vernac_begin_segment ~interactive f]
fn ve_vernac_begin_segment(
  interactive~ : Bool,
  f : () -> Unit raise,
) -> TypedVernac {
  let run = (_ : NoState) => {
    f()
    no_state
  }
  if interactive {
    Vernactypes::typed_vernac(
      {
        prog: Prog::push(),
        proof: VernactypesProof::reject(),
        opaque_access: OpaqueAccess::ignore(),
      },
      run,
    )
  } else {
    Vernactypes::typed_vernac(
      {
        prog: Prog::ignore(),
        proof: VernactypesProof::ignore(),
        opaque_access: OpaqueAccess::ignore(),
      },
      run,
    )
  }
}

// ---------------------------------------------------------------------------
// Libraries
// ---------------------------------------------------------------------------

///|
let ve_warn_require_in_section : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="require-in-section",
  category=@lib.CoreCategories::fragile(),
  _ => {
    @lib.strbrk("Use of “Require” inside a section is fragile.") +
    @lib.spc() +
    @lib.strbrk(
      "It is not recommended to use this functionality in finished proof scripts.",
    )
  },
)

///|
/// [Vernacentries.vernac_require_interp]: interp phase of the require
/// command.
pub fn vernac_require_interp(
  needed : @list.List[LibraryT],
  modrefl : @list.List[@kernel.DirPath],
  export_ : ExportWithCats?,
  qidl : @list.List[(@library.Qualid, ImportFilterExpr)],
) -> Unit raise {
  if @library.Lib::sections_are_opened() {
    ve_warn_require_in_section.warn(())
  }
  match export_ {
    None =>
      for x in qidl {
        match x {
          (_, ImportAll) => ()
          (q, ImportNames(_)) =>
            @lib.user_err(
              loc?=q.loc,
              @lib.str("Used an import filter without importing."),
            )
        }
      }
    Some((_, cats)) =>
      if cats is Some(_) {
        ve_check_no_filter_when_using_cats(qidl)
      }
  }
  if @interp.dump() {
    ve_list_iter2(qidl, modrefl, (x, dp) => {
      @interp.dump_libref(loc?=x.0.loc, dp, "lib")
    })
  }
  // Coq_config.gc_ramp_up: identity here
  // Load
  Library::require_library_from_dirpath(needed)
  // Import
  match export_ {
    Some((export_, cats)) => {
      let cats = ve_interp_import_cats(cats)
      ve_list_iter2(modrefl, qidl, (m, x) => {
        ve_import_module_with_filter(export_, cats, MPfile(m), x.1)
      })
    }
    None => ()
  }
}

///|
/// [List.iter2] ([Invalid_argument] on lists of different lengths aborts).
fn[A, B] ve_list_iter2(
  l1 : @list.List[A],
  l2 : @list.List[B],
  f : (A, B) -> Unit raise,
) -> Unit raise {
  let a1 = l1.to_array()
  let a2 = l2.to_array()
  if a1.length() != a2.length() {
    abort("List.iter2: Invalid_argument")
  }
  for i in 0..<a1.length() {
    f(a1[i], a2[i])
  }
}

///|
/// [Vernacentries.vernac_require]: vernacular require command, used by the
/// command line.
pub fn vernac_require(
  intern~ : LibraryIntern,
  from : @library.Qualid?,
  export_ : ExportWithCats?,
  qidl : @list.List[(@library.Qualid, ImportFilterExpr)],
) -> Unit raise {
  let (needed, modrefl) = @lib.Flags::with_modified_ref(
    @lib.in_synterp_phase,
    _ => Some(true),
    _ => synterp_require(intern~, from, export_, qidl),
    (),
  )
  @lib.Flags::with_modified_ref(
    @lib.in_synterp_phase,
    _ => Some(false),
    _ => vernac_require_interp(needed, modrefl, export_, qidl),
    (),
  )
}

// ---------------------------------------------------------------------------
// Coercions and canonical structures
// ---------------------------------------------------------------------------

///|
/// [vernac_canonical]
fn ve_vernac_canonical(
  local_~ : Bool?,
  r : @interp.OrByNotation[@library.Qualid],
) -> Unit raise {
  declare_canonical_structure(local_?, ve_smart_global(r))
}

///|
/// [vernac_coercion]
fn ve_vernac_coercion(
  atts~ : VernacFlags,
  ref_ : @interp.OrByNotation[@library.Qualid],
  qidst : (CoercionClass, CoercionClass)?,
) -> Unit raise {
  let ref1 = ve_smart_global(ref_)
  match qidst {
    Some((qids, qidt)) => {
      let (local_, reversible) = Attributes::parse(
        Attributes::combine(attr_locality, attr_reversible),
        atts,
      )
      let local_ = @library.enforce_locality(local_)
      let reversible = reversible.unwrap_or(false)
      let target = cl_of_qualid(qidt)
      let source = cl_of_qualid(qids)
      try_add_new_coercion_with_target(
        ref1,
        local_~,
        reversible~,
        source~,
        target~,
      )
      ve_if_verbose_msg_info(
        @printing.pr_global(ref1) + @lib.str(" is now a coercion"),
      )
    }
    None =>
      match Attributes::parse(attr_reversible, atts) {
        None =>
          @lib.user_err(@lib.str("Expected `: Sourceclass >-> Targetclass`."))
        Some(reversible) => change_reverse(ref1, reversible~)
      }
  }
}

///|
/// [vernac_identity_coercion]
fn ve_vernac_identity_coercion(
  atts~ : VernacFlags,
  id : Lident,
  qids : CoercionClass,
  qidt : CoercionClass,
) -> Unit raise {
  let (local_, poly) = Attributes::parse(
    Attributes::combine(attr_locality, attr_polymorphic),
    atts,
  )
  let local_ = @library.enforce_locality(local_)
  let target = cl_of_qualid(qidt)
  let source = cl_of_qualid(qids)
  let poly = @engine.PolyFlags::of_univ_poly(poly) // FIXME cumulativity not handled
  try_add_new_identity_coercion(id, local_~, poly~, source~, target~)
}

// ---------------------------------------------------------------------------
// Type classes
// ---------------------------------------------------------------------------

///|
/// [vernac_instance_program]
fn ve_vernac_instance_program(
  atts~ : VernacFlags,
  pm~ : OblState,
  name : @interp.NameDecl,
  bl : @list.List[@interp.LocalBinderExpr],
  t : @interp.ConstrExpr,
  props : (Bool, @interp.ConstrExpr)?,
  info : HintInfoExpr,
) -> OblState raise {
  @interp.dump_constraint(name.0, false, "inst")
  let ((locality, poly), sealed_) = Attributes::parse(
    Attributes::combine(
      Attributes::combine(attr_hint_locality, attr_poly(Definition)),
      DefAttributes::sealed(),
    ),
    atts,
  )
  let (pm, _id) = new_instance_program(
    sealed=sealed_,
    pm~,
    locality~,
    poly~,
    name,
    bl,
    t,
    props,
    info,
  )
  pm
}

///|
/// [vernac_instance_interactive]
fn ve_vernac_instance_interactive(
  atts~ : VernacFlags,
  name : @interp.NameDecl,
  bl : @list.List[@interp.LocalBinderExpr],
  t : @interp.ConstrExpr,
  info : HintInfoExpr,
  props : (Bool, @interp.ConstrExpr)?,
) -> DeclareProof raise {
  @interp.dump_constraint(name.0, false, "inst")
  let (locality, poly) = Attributes::parse(
    Attributes::combine(attr_hint_locality, attr_poly(Definition)),
    atts,
  )
  let (_id, pstate) = new_instance_interactive(
    locality~,
    poly~,
    name,
    bl,
    t,
    info,
    props,
  )
  pstate
}

///|
/// [vernac_instance]
fn ve_vernac_instance(
  atts~ : VernacFlags,
  name : @interp.NameDecl,
  bl : @list.List[@interp.LocalBinderExpr],
  t : @interp.ConstrExpr,
  props : (Bool, @interp.ConstrExpr),
  info : HintInfoExpr,
) -> Unit raise {
  @interp.dump_constraint(name.0, false, "inst")
  let ((locality, poly), sealed_) = Attributes::parse(
    Attributes::combine(
      Attributes::combine(attr_hint_locality, attr_poly(Definition)),
      DefAttributes::sealed(),
    ),
    atts,
  )
  let _id : Lident = new_instance(
    locality~,
    poly~,
    sealed=sealed_,
    name,
    bl,
    t,
    props,
    info,
  )
  ()
}

///|
/// [vernac_declare_instance]
fn ve_vernac_declare_instance(
  atts~ : VernacFlags,
  id : @interp.IdentDecl,
  bl : @list.List[@interp.LocalBinderExpr],
  inst : @interp.ConstrExpr,
  pri : HintInfoExpr,
) -> Unit raise {
  @interp.dump_definition(id.0, false, "inst")
  let ((program, locality), poly) = Attributes::parse(
    Attributes::combine(
      Attributes::combine(attr_program, attr_hint_locality),
      attr_poly(Definition),
    ),
    atts,
  )
  declare_new_instance(
    program_mode=program,
    locality~,
    poly~,
    id,
    bl,
    inst,
    pri,
  )
}

///|
/// [vernac_context]
fn ve_vernac_context(
  atts~ : VernacFlags,
  ctx : @list.List[@interp.LocalBinderExpr],
) -> Unit raise {
  let (program_mode, poly) = Attributes::parse(
    Attributes::combine(attr_program, attr_poly(Assumption)),
    atts,
  )
  do_context(program_mode~, poly~, ctx)
}

///|
/// [vernac_existing_instance]
fn ve_vernac_existing_instance(
  atts~ : VernacFlags,
  insts : @list.List[(@library.Qualid, HintInfoExpr)],
) -> Unit raise {
  let locality = Attributes::parse(attr_hint_locality, atts)
  for x in insts {
    let (id, info) = x
    let g = qualid_global(id)
    existing_instance(loc?=id.loc, locality, g, Some(info))
  }
}

///|
/// [vernac_existing_class]
fn ve_vernac_existing_class(id : @library.Qualid) -> Unit raise {
  declare_existing_class(qualid_global(id))
}

// ---------------------------------------------------------------------------
// Solving
// ---------------------------------------------------------------------------

///|
/// [Vernacentries.command_focus]
pub let command_focus : @proofs.FocusKind[Unit] = @proofs.new_focus_kind(
  "command_focus",
)

///|
/// [focus_command_cond]
let ve_focus_command_cond : @proofs.FocusCondition[Unit] = @proofs.no_cond(
  command_focus,
)

///|
/// [vernac_set_end_tac]
fn ve_vernac_set_end_tac(
  pstate : DeclareProof,
  tac : @tactics.RawGenericTactic,
) -> DeclareProof raise {
  let tac = @tactics.Gentactic::intern(@library.Global::env(), tac)
  DeclareProof::set_endline_tactic(tac, pstate)
}

// ---------------------------------------------------------------------------
// Commands
// ---------------------------------------------------------------------------

///|
/// [vernac_create_hintdb]
fn ve_vernac_create_hintdb(
  module_local~ : Bool,
  id : String,
  b : Bool,
) -> Unit raise {
  @tactics.create_hint_db(module_local, id, @kernel.transparent_state_full, b)
}

///|
let ve_warn_implicit_core_hint_db : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="implicit-core-hint-db",
  category=@lib.Deprecation::get_generic_cat("8.10"),
  _ => {
    @lib.strbrk(
      "Adding and removing hints in the core database implicitly is deprecated. ",
    ) +
    @lib.strbrk("Please specify a hint database.")
  },
)

///|
let ve_warn_implicit_create_hint_db : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="implicit-create-hint-db",
  category=@lib.Deprecation::get_generic_cat("9.2"),
  db => {
    @lib.strbrk(
      "Implicitly declaring hint databases is deprecated. Please explicitly create ",
    ) +
    @lib.quote(@lib.str(db))
  },
)

///|
/// [vernac_remove_hints]
fn ve_vernac_remove_hints(
  atts~ : VernacFlags,
  dbnames : @list.List[String],
  ids : @list.List[@library.Qualid],
) -> Unit raise {
  let locality = Attributes::parse(attr_hint_locality, atts)
  let dbnames = if dbnames.is_empty() {
    ve_warn_implicit_core_hint_db.warn(())
    @list.singleton("core")
  } else {
    dbnames
  }
  let refs = ids.map(id => @interp.global_with_alias(id))
  @tactics.remove_hints(locality~, dbnames, refs)
}

///|
/// [vernac_hints]
fn ve_vernac_hints(
  atts~ : VernacFlags,
  dbnames : @list.List[String],
  h : HintsExpr,
) -> Unit raise {
  let dbnames = if dbnames.is_empty() {
    ve_warn_implicit_core_hint_db.warn(())
    @list.singleton("core")
  } else {
    dbnames
  }
  let (locality, poly) = Attributes::parse(
    Attributes::combine(attr_hint_locality, attr_polymorphic),
    atts,
  )
  for db in dbnames {
    if db == "nocore" {
      ()
    } else {
      ignore(@tactics.searchtable_map(db)) catch {
        @library.NotFound => {
          ve_warn_implicit_create_hint_db.warn(db)
          @tactics.create_hint_db(
            false, db, @kernel.transparent_state_empty, false,
          )
        }
      }
    }
  }
  let poly = @engine.PolyFlags::of_univ_poly(poly) // FIXME cumulativity not handled
  @tactics.add_hints(locality~, dbnames, interp_hints(poly~, h))
}

///|
let ve_warn_deprecated_notation_for_abbreviation : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="notation-for-abbreviation",
  category=@lib.Deprecation::get_generic_cat("9.2"),
  quickfix=(loc, _) => [@lib.Quickfix::make(loc~, @lib.str("Abbreviation"))],
  _ => {
    @lib.strbrk(
      "Use of \"Notation\" keyword for abbreviations is deprecated, use \"Abbreviation\" instead.",
    )
  },
)

///|
/// [vernac_abbreviation]
fn ve_vernac_abbreviation(
  warn_old_notation~ : @lib.Loc?,
  atts~ : VernacFlags,
  lid : Lident,
  x : (@list.List[String], @interp.ConstrExpr),
  only_parsing : @list.List[@lib.CAst[SyntaxModifier]],
) -> Unit raise {
  match warn_old_notation {
    Some(loc) => ve_warn_deprecated_notation_for_abbreviation.warn((), loc~)
    None => ()
  }
  let (local_, user_warns) = Attributes::parse(
    Attributes::combine(
      attr_hint_locality_no_sections, attr_user_warns_with_use_globref_instead,
    ),
    atts,
  )
  @interp.dump_definition(lid, false, "abbrev")
  add_abbreviation(
    local_~,
    user_warns,
    @library.Global::env(),
    lid.v,
    x,
    only_parsing,
  )
}

///|
/// [default_env]
fn ve_default_env() -> @interp.NotationInterpEnv {
  {
    ninterp_var_type: @sorted_map.SortedMap::empty(),
    ninterp_raw_types: List([]),
  }
}

///|
/// [vernac_reserve]
fn ve_vernac_reserve(bl : @list.List[SimpleBinder]) -> Unit raise {
  for x in bl {
    let (idl, c) = x
    let env = @library.Global::env()
    let sigma = @engine.EvarMap::from_env(env)
    let (t, ctx) = @interp.interp_type(env, sigma, c)
    let t = {
      let flags = { ..@pretyping.DetypeFlags::current(), universes: false, }
      @pretyping.detype(
        Now,
        flags~,
        avoid?=ve_no_avoid,
        env,
        @engine.EvarMap::from_ustate(ctx),
        t,
      )
    }
    let (t, _) = @interp.notation_constr_of_glob_constr(ve_default_env(), t)
    @interp.declare_reserved_type(idl, t)
  }
}

///|
let ve_no_avoid : (@engine.Generator[@engine.Fresh], @engine.Fresh)? = None

///|
/// [vernac_generalizable]
fn ve_vernac_generalizable(
  local_~ : Bool?,
  gen : @list.List[Lident]?,
) -> Unit raise {
  let local_ = local_.unwrap_or(true)
  @interp.declare_generalizable(local_~, gen)
}

// ---------------------------------------------------------------------------
// Options declared by Vernacentries
// ---------------------------------------------------------------------------

///|
/// The debug flag [Vmbytegen.dump_bytecode_flag] (the VM is not ported).
let ve_dump_bytecode_flag : Ref[Bool] = Ref(false)

///|
/// The debug flag [Vmlambda.dump_lambda_flag] (the VM is not ported).
let ve_dump_lambda_flag : Ref[Bool] = Ref(false)

///|
fn ve_declare_bool_option(
  key : Array[String],
  read : () -> Bool,
  write : (Bool) -> Unit raise,
) -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: key,
    optread: read,
    optwrite: write,
  }) catch {
    _ => abort("Vernacentries: failed to declare option")
  }
}

///|
fn init {
  ve_declare_bool_option(
    ["Allow", "StrictProp"],
    () => @library.Global::sprop_allowed(),
    b => @library.Global::set_allow_sprop(b),
  )
  ve_declare_bool_option(["Silent"], () => @lib.quiet.val, b => {
    @lib.quiet.val = b
  })
  ve_declare_bool_option(
    ["Implicit", "Arguments"],
    () => @interp.is_implicit_args(),
    b => @interp.make_implicit_args(b),
  )
  ve_declare_bool_option(
    ["Strict", "Implicit"],
    () => @interp.is_strict_implicit_args(),
    b => @interp.make_strict_implicit_args(b),
  )
  ve_declare_bool_option(
    ["Strongly", "Strict", "Implicit"],
    () => @interp.is_strongly_strict_implicit_args(),
    b => @interp.make_strongly_strict_implicit_args(b),
  )
  ve_declare_bool_option(
    ["Contextual", "Implicit"],
    () => @interp.is_contextual_implicit_args(),
    b => @interp.make_contextual_implicit_args(b),
  )
  ve_declare_bool_option(
    ["Reversible", "Pattern", "Implicit"],
    () => @interp.is_reversible_pattern_implicit_args(),
    b => @interp.make_reversible_pattern_implicit_args(b),
  )
  ve_declare_bool_option(
    ["Maximal", "Implicit", "Insertion"],
    () => @interp.is_maximal_implicit_args(),
    b => @interp.make_maximal_implicit_args(b),
  )
  ve_declare_bool_option(
    ["Kernel", "Term", "Sharing"],
    () => @library.Global::typing_flags().share_reduction,
    b => @library.Global::set_share_reduction(b),
  )
  ve_declare_bool_option(
    ["Kernel", "Conversion", "Dep", "Heuristic"],
    () => @library.Global::typing_flags().unfold_dep_heuristic,
    b => @library.Global::set_unfold_dep_heuristic(b),
  )
  ve_declare_bool_option(
    ["Kernel", "Conversion", "Height", "Heuristic"],
    () => @library.Global::typing_flags().unfold_height_heuristic,
    b => @library.Global::set_unfold_height_heuristic(b),
  )
  @library.declare_int_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Printing", "Depth"],
    optread: () => get_depth_boxes(),
    optwrite: v => set_depth_boxes(v),
  }) catch {
    _ => abort("Vernacentries: failed to declare option")
  }
  @library.declare_int_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Printing", "Width"],
    optread: () => get_margin(),
    optwrite: v => set_margin(v),
  }) catch {
    _ => abort("Vernacentries: failed to declare option")
  }
  // no summary: handled as part of the debug state
  @library.declare_option(no_summary=true, kind=@library.bool_kind, {
    optstage: Interp,
    optdepr: Some(
      @lib.Deprecation::make(
        since="9.1",
        note="Set Debug \"vmbytecode\" instead.",
      ),
    ),
    optkey: ["Dump", "Bytecode"],
    optread: () => ve_dump_bytecode_flag.val,
    optwrite: b => ve_dump_bytecode_flag.val = b,
  }) catch {
    _ => abort("Vernacentries: failed to declare option")
  }
  // no summary: handled as part of the debug state
  @library.declare_option(no_summary=true, kind=@library.bool_kind, {
    optstage: Interp,
    optdepr: Some(
      @lib.Deprecation::make(
        since="9.1",
        note="Set Debug \"vmlambda\" instead.",
      ),
    ),
    optkey: ["Dump", "Lambda"],
    optread: () => ve_dump_lambda_flag.val,
    optwrite: b => ve_dump_lambda_flag.val = b,
  }) catch {
    _ => abort("Vernacentries: failed to declare option")
  }
  ve_declare_bool_option(
    ["Parsing", "Explicit"],
    () => @interp.parsing_explicit.val,
    b => @interp.parsing_explicit.val = b,
  )
  @library.declare_append_only_option(
    preprocess=flags => {
      @lib.CWarnings::check_unknown_warnings(flags)
      @lib.CWarnings::normalize_flags_string(flags)
    },
    sep=",",
    {
      optstage: Synterp,
      optdepr: None,
      optkey: ["Warnings"],
      optread: () => @lib.CWarnings::get_flags(),
      optwrite: s => @lib.CWarnings::set_flags(s),
    },
  ) catch {
    _ => abort("Vernacentries: failed to declare option")
  }
  @library.declare_append_only_option(sep=",", {
    optstage: Synterp,
    optdepr: None,
    optkey: ["Debug"],
    optread: () => @lib.CDebug::get_flags(),
    optwrite: s => @lib.CDebug::set_flags(s),
  }) catch {
    _ => abort("Vernacentries: failed to declare option")
  }
  ve_declare_bool_option(
    ["Guard", "Checking"],
    () => @library.Global::typing_flags().check_guarded,
    b => @library.Global::set_check_guarded(b),
  )
  ve_declare_bool_option(
    ["Positivity", "Checking"],
    () => @library.Global::typing_flags().check_positive,
    b => @library.Global::set_check_positive(b),
  )
  ve_declare_bool_option(
    ["Universe", "Checking"],
    () => @library.Global::typing_flags().check_universes,
    b => @library.Global::set_check_universes(b),
  )
  ve_declare_bool_option(
    ["Indices", "Matter"],
    () => @library.Global::typing_flags().indices_matter,
    b => @library.Global::set_indices_matter(b),
  )
  ve_declare_bool_option(
    ["Definitional", "UIP"],
    () => @library.Global::typing_flags().allow_uip,
    b => {
      @library.Global::set_typing_flags({
        ..@library.Global::typing_flags(),
        allow_uip: b,
      })
    },
  )
}

// ---------------------------------------------------------------------------
// Strategy, Opaque, Transparent
// ---------------------------------------------------------------------------

///|
/// [vernac_set_strategy]
fn ve_vernac_set_strategy(
  local_~ : Bool?,
  l : @list.List[
    (@kernel.OracleLevel, @list.List[@interp.OrByNotation[@library.Qualid]]),
  ],
) -> Unit raise {
  let local_ = local_.unwrap_or(false)
  fn glob_ref(
    r : @interp.OrByNotation[@library.Qualid],
  ) -> @pretyping.EvaluableRef raise {
    match ve_smart_global(r) {
      ConstRef(sp) =>
        match @pretyping.PrimitiveProjections::find_opt(sp) {
          None => EvalConstRef(sp)
          Some(p) => EvalProjectionRef(p)
        }
      VarRef(id) => EvalVarRef(id)
      _ =>
        @lib.user_err(
          @lib.str(
            "Cannot set an inductive type or a constructor as transparent.",
          ),
        )
    }
  }

  let l = ve_list_map(l, x => (x.0, ve_list_map(x.1, glob_ref)))
  @tactics.set_strategy(local_, l)
}

///|
/// [List.map] with a raising function, applying it from left to right (as
/// OCaml's [List.map] on the lists used here).
fn[A, B] ve_list_map(
  l : @list.List[A],
  f : (A) -> B raise,
) -> @list.List[B] raise {
  let res = []
  for x in l {
    res.push(f(x))
  }
  @list.List(res)
}

///|
/// [vernac_set_opacity ~on_proj_constant ~local (v,l)]
fn ve_vernac_set_opacity(
  on_proj_constant~ : Bool,
  local_~ : Bool?,
  vl : (@kernel.OracleLevel, @list.List[@interp.OrByNotation[@library.Qualid]]),
) -> Unit raise {
  let (v, l) = vl
  let local_ = local_.unwrap_or(true)
  fn glob_ref(
    r : @interp.OrByNotation[@library.Qualid],
  ) -> @pretyping.EvaluableRef raise {
    match ve_smart_global(r) {
      ConstRef(sp) =>
        match @pretyping.PrimitiveProjections::find_opt(sp) {
          None if on_proj_constant =>
            @lib.user_err(
              @lib.str(
                "Only compatibility constant opacity can be set this way.",
              ),
            )
          None => EvalConstRef(sp)
          Some(_) if on_proj_constant => EvalConstRef(sp)
          Some(p) => EvalProjectionRef(p)
        }
      VarRef(id) => EvalVarRef(id)
      _ =>
        @lib.user_err(
          @lib.str(
            "Cannot set an inductive type or a constructor as transparent.",
          ),
        )
    }
  }
  let l = ve_list_map(l, glob_ref)
  @tactics.set_strategy(local_, @list.singleton((v, l)))
}

// ---------------------------------------------------------------------------
// Queries: Check, Eval, Compute
// ---------------------------------------------------------------------------

///|
/// [get_current_context_of_args ~pstate glopt]
fn ve_get_current_context_of_args(
  pstate~ : DeclareProof?,
  n : Int32?,
) -> (@engine.EvarMap, @kernel.Env) raise {
  match pstate {
    None => {
      let env = @library.Global::env()
      (@engine.EvarMap::from_env(env), env)
    }
    Some(lemma) =>
      match n {
        Some(n) => lemma.get_goal_context(n)
        None => lemma.get_current_context()
      }
  }
}

///|
/// [query_command_selector]
fn ve_query_command_selector(
  loc? : @lib.Loc,
  sel : @proofs.GoalSelect?,
) -> Int32? raise {
  match sel {
    None => None
    Some(SelectList(More(NthSelector(n), tail=Empty))) => Some(n)
    _ =>
      @lib.user_err(
        loc?,
        @lib.str(
          "Query commands only support the single numbered goal selector.",
        ),
      )
  }
}

///|
/// [Vernacentries.check_may_eval env sigma redexp rc]: the output of
/// [Check] and [Eval].
pub fn check_may_eval(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  redexp : @tactics.RawRedExpr?,
  rc : @interp.ConstrExpr,
) -> @lib.Pp raise {
  let gc = @interp.intern_unknown_if_term_or_type(env, sigma, rc)
  let (sigma, c) = @pretyping.understand_tcc(env, sigma, gc)
  let sigma = @pretyping.solve_unif_constraints_with_heuristics(env, sigma)
  @pretyping.check_problems_are_solved(env, sigma)
  let { uj_val: c, uj_type: ty, } = @pretyping.get_judgment_of(env, sigma, c)
  let (sigma, c) = match redexp {
    None => (sigma, c)
    Some(r) => {
      let (sigma, r) = @tactics.interp_redexp_no_ltac(env, sigma, r)
      let (r, _) = @tactics.reduction_of_red_expr(env, r)
      let (sigma, c) = r(env, sigma, c)
      (sigma, c)
    }
  }
  let pp = {
    let l = @engine.undefined_evars_of_term(sigma, c).union(
      @engine.undefined_evars_of_term(sigma, ty),
    )
    let j : @kernel.Judgment = {
      uj_val: c,
      uj_type: @pretyping.nf_betaiota(env, sigma, ty),
    }
    let tl = @printing.pr_ne_evar_set(
      @lib.fnl() + @lib.str("where") + @lib.fnl(),
      @lib.mt(),
      sigma,
      l,
    )
    print_judgment(env, sigma, j) + tl
  }
  let hdr = if redexp is Some(_) { @lib.str("     = ") } else { @lib.mt() }
  let ppunivs = {
    let ctx = sigma.sort_context_set()
    // NB: flags only used for collapse_sort_variables
    // XXX get current option value instead of default?
    let sigma1 = sigma.minimize_universes(poly=@engine.PolyFlags::default())
    let ctx1 = sigma1.sort_context_set()
    let defsorts = ctx.qvars.difference(ctx1.qvars).to_array()
    let defunivs = @kernel.level_set_elements(
      ctx.levels.difference(ctx1.levels),
    )
    let pr_defsort = (q : @kernel.QVar) => {
      @engine.pr_evd_qvar(sigma, q) +
      @lib.str(" := ") +
      @engine.pr_evd_quality(sigma1, sigma1.ustate().nf_qvar(q))
    }
    let pr_defuniv = (u : @kernel.Level) => {
      @engine.pr_evd_level(sigma, u) +
      @lib.str(" := ") +
      @engine.pr_universe(
        l => @engine.pr_evd_level(sigma, l),
        sigma1.ustate().nf_universe(@kernel.Universe::make(u)),
      )
    }
    if @pretyping.print_universes.val && !ctx.is_empty() {
      @lib.fnl() +
      @printing.pr_in_comment(
        ctx.pr(sigma.sort_printer()) +
        @lib.fnl() +
        (if defsorts.is_empty() {
          @lib.mt()
        } else {
          @lib.v(
            1,
            @lib.str("Collapsed sorts:") +
            @lib.cut() +
            @lib.prvect_with_sep(@lib.cut, pr_defsort, defsorts[:]),
          ) +
          @lib.fnl()
        }) +
        (if defunivs.is_empty() {
          @lib.mt()
        } else {
          @lib.v(
            1,
            @lib.str("Minimized universes:") +
            @lib.cut() +
            @lib.prvect_with_sep(@lib.cut, pr_defuniv, defunivs[:]),
          ) +
          @lib.fnl()
        }) +
        @lib.v(
          1,
          @lib.str("Normalized constraints:") +
          @lib.cut() +
          ctx1.pr(sigma.sort_printer()),
        ),
      )
    } else {
      @lib.mt()
    }
  }
  hdr + pp + ppunivs
}

///|
/// [vernac_check_may_eval ~pstate redexp glopt rc]
fn ve_vernac_check_may_eval(
  pstate~ : DeclareProof?,
  redexp : @tactics.RawRedExpr?,
  glopt : @proofs.GoalSelect?,
  rc : @interp.ConstrExpr,
) -> @lib.Pp raise {
  let glopt = ve_query_command_selector(glopt)
  let (sigma, env) = ve_get_current_context_of_args(pstate~, glopt)
  check_may_eval(env, sigma, redexp, rc)
}

///|
/// [vernac_declare_reduction ~local s r]
fn ve_vernac_declare_reduction(
  local_~ : Bool?,
  s : String,
  r : @tactics.RawRedExpr,
) -> Unit raise {
  let local_ = local_.unwrap_or(false)
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @tactics.declare_red_expr(
    local_,
    s,
    @tactics.interp_redexp_no_ltac(env, sigma, r).1,
  )
}

///|
/// [vernac_global_check]: the same as Check but avoiding the current goal
/// context if any.
fn ve_vernac_global_check(c : @interp.ConstrExpr) -> @lib.Pp raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let c = @interp.intern_constr(env, sigma, c)
  let (sigma, c) = @pretyping.understand_tcc(
    flags=@pretyping.all_and_fail_flags,
    env,
    sigma,
    c,
  )
  let sigma = sigma.collapse_sort_variables(only_above_prop=false)
  let c = @engine.to_constr(sigma, c)
  let uctx = sigma.sort_context_set()
  // always empty due to collapse
  guard uctx.qvars.is_empty() && uctx.csts.elims.is_empty() else {
    abort("Vernacentries.vernac_global_check: assertion failed")
  }
  let env = env.push_context_set(uctx.levels, uctx.csts.univs, strict=false)
  let j = @kernel.infer(env, c)
  let j : @kernel.Judgment = { uj_val: j.uj_val, uj_type: j.uj_type, }
  print_judgment(env, @engine.EvarMap::from_env(env), j) +
  @printing.pr_sort_context_set(sigma, uctx)
}

///|
/// The exception [NoHyp] local to [print_about_hyp_globs].
priv suberror VeNoHyp {
  VeNoHyp(String?)
}

///|
/// [List.nth_opt l n]: raises [Invalid_argument "List.nth"] when [n < 0].
fn[A] ve_list_nth_opt(l : @list.List[A], n : Int32) -> A? raise {
  if n < 0 {
    raise @clib.InvalidArgument("List.nth")
  }
  l.nth(n)
}

///|
/// [print_about_hyp_globs ~pstate ?loc ref_or_by_not udecl glopt]: printing
/// "About" information of a hypothesis of the current goal. We only print
/// the type and a small statement to this comes from the goal.
/// Precondition: there must be at least one current goal.
fn ve_print_about_hyp_globs(
  pstate~ : DeclareProof?,
  loc? : @lib.Loc,
  ref_or_by_not : @interp.OrByNotation[@library.Qualid],
  udecl : @engine.UnivNameList?,
  glopt : @proofs.GoalSelect?,
) -> @lib.Pp raise {
  let body = () => {
    // Fallback early to globals
    let pstate = match pstate {
      None => raise VeNoHyp(None)
      Some(pstate) => pstate
    }
    // FIXME error on non None udecl if we find the hyp.
    let glnumopt = ve_query_command_selector(loc?, glopt)
    let pf = pstate.get()
    let { goals, sigma, .. } = pf.data()
    let (ev, id) = match (glnumopt, ref_or_by_not.v) {
      (None, AN(qid)) if @library.qualid_is_ident(qid) =>
        // goal number not given, catch any failure
        (
          match goals.nth(0) {
            None => raise VeNoHyp(None)
            Some(goal) => goal
          },
          @library.qualid_basename(qid),
        )
      (Some(n), AN(qid)) if @library.qualid_is_ident(qid) =>
        // goal number given, catch if wong
        (
          match ve_list_nth_opt(goals, n - 1) {
            None =>
              @lib.user_err(
                loc?,
                @lib.str("No such goal: ") + @lib.int(n) + @lib.str("."),
              )
            Some(goal) => goal
          },
          @library.qualid_basename(qid),
        )
      (_, _) => raise VeNoHyp(None)
    }
    let hyps = @engine.evar_filtered_hyps(sigma.find_undefined(ev))
    let decl = match hyps.env_named_map.get(id) {
      Some(decl) => decl
      None => raise VeNoHyp(Some(id))
    }
    let is_secvar = @engine.is_section_variable_sign(hyps, id)
    let natureofid = match (is_secvar, decl) {
      (true, NLocalAssum(_, _, _)) => "Section variable"
      (true, NLocalDef(_, _, _, _)) => "Section letin"
      (false, NLocalAssum(_, _, _)) => "Hypothesis of the goal context"
      (false, NLocalDef(_, _, _, _)) => "Constant (let in) of the goal context"
    }
    let (sigma, env) = pstate.get_current_context()
    @lib.v(
      0,
      @lib.str(id) +
      @lib.str(":") +
      @printing.pr_econstr_env(env, sigma, decl.get_type()) +
      @lib.fnl() +
      @lib.fnl() +
      @lib.str(natureofid) +
      @lib.str("."),
    )
  }
  body() catch {
    // fallback to globals
    VeNoHyp(idopt) => {
      let (sigma, env) = get_current_or_global_context(pstate=None)
      let pp = print_about(env, sigma, ref_or_by_not, udecl)
      let ppvar = match idopt {
        None => @lib.mt()
        Some(id) =>
          if @library.Global::env().mem_named(id) {
            @lib.fnl() +
            @lib.str("Section variable ") +
            @lib.str(id) +
            @lib.str(" has been cleared in the current goal.")
          } else {
            @lib.mt()
          }
      }
      pp + ppvar
    }
    e => raise e
  }
}

///|
/// [prglob_without_notations]
fn ve_prglob_without_notations(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @pretyping.GlobConstr,
) -> @lib.Pp raise {
  let flags = { ..@pretyping.ExternFlags::current(), notations: false, }
  @printing.pr_glob_constr_env(flags~, env, sigma, c)
}

///|
/// [vernac_print_debug_delta]
fn ve_vernac_print_debug_delta(qid : @library.Qualid?) -> @lib.Pp raise {
  let env = @library.Global::env()
  let delta = match qid {
    None => {
      let senv = @library.Global::safe_env()
      @kernel.delta_of_senv(senv)
    }
    Some(qid) =>
      try @library.Nametab::locate_modtype(qid) catch {
        @library.NotFound =>
          try @library.Nametab::locate_module(qid) catch {
            @library.NotFound =>
              @lib.user_err(
                @lib.str("Unknown module or module type ") +
                @library.pr_qualid(qid),
              )
            e => raise e
          } noraise {
            mp => {
              let mb = @library.Global::lookup_module(mp)
              @kernel.of_body_delta_resolver(@kernel.mod_delta(mb))
            }
          }
        e => raise e
      } noraise {
        mp => {
          let mb = @library.Global::lookup_modtype(mp)
          @kernel.mod_delta(mb)
        }
      }
  }
  fn prc(c : @kernel.UnivAbstracted[@kernel.Constr]) -> @lib.Pp raise {
    @printing.pr_lconstr_env(
      env,
      @engine.EvarMap::from_env(env),
      c.univ_abstracted_value,
    )
  }
  @kernel.debug_pr_delta(prc, delta)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(ve_warn_not_importable)
  @clib.keep_alive(ve_in_export_names)
  @clib.keep_alive(ve_warn_require_in_section)
  @clib.keep_alive(command_focus)
  @clib.keep_alive(ve_warn_implicit_core_hint_db)
  @clib.keep_alive(ve_warn_implicit_create_hint_db)
  @clib.keep_alive(ve_warn_deprecated_notation_for_abbreviation)
}
