// Port of vernac/declareInd.ml (+ declareInd.mli): registering a mutual
// inductive definition together with its associated schemes (the
// libobjects "INDUCTIVE" and "PRIMPROJS", the checks of Variant/Record
// declarations, the implicit arguments, argument scopes and universe
// binders of the inductive types and constructors, and the default schemes
// through Indschemes).
//
// Names: [declare_schemes] is [DeclareSchemes] (see below),
// [default_dep_elim] is [DefaultDepElim], [one_inductive_impls] is
// [OneInductiveImpls], [indlocs] is [Indlocs]; [do_scheme_all] is
// [DeclareInd::do_scheme_all] (Indschemes keeps the plain [do_scheme_all]);
// the [Internal] submodule is the namespace [DeclareIndInternal::]
// ([inductive_obj] is the abstract type [InductiveObj],
// [Internal.objInductive] is [DeclareIndInternal::obj_inductive()]).
// Private helpers carry the prefix [dind_].
//
// Deviations:
// - The constructors of [declare_schemes] ([None | Default]) are
//   [NoSchemes | DefaultSchemes]: a constructor [None] would clash with
//   [Option]'s inside the package.
// - The printer of the warning "non-primitive-record" cannot raise: if the
//   inductive is not in the name table ([Nametab.pr_global_env] raising
//   [Not_found], an anomaly upstream unless in the debugger) it aborts.
// - [UVars.subst_univs_level_abstract_universe_context] is written inline
//   in [globalize_mie].
// - The optional [?all_depth] of [Indschemes.declare_mind_function] is an
//   explicit [Int?] argument of [DeclareMindFunction].

///|
/// [DeclareInd.one_inductive_impls]: the implicit arguments of an inductive
/// type and of its constructors.
pub type OneInductiveImpls = (
  @interp.ManualImplicits,
  @list.List[@interp.ManualImplicits],
)

///|
/// [DeclareInd.default_dep_elim]
#derive(Eq, Debug)
pub(all) enum DefaultDepElim {
  DefaultElim
  PropButDepElim
}

///|
/// [DeclareInd.indlocs]: inductive type and constructor locs, for .glob and
/// src loc info.
pub type Indlocs = @list.List[(@lib.Loc?, @list.List[@lib.Loc?])]

///|
/// [DeclareInd.declare_schemes] ([None | Default] upstream).
#derive(Eq, Debug)
pub(all) enum DeclareSchemes {
  NoSchemes
  DefaultSchemes
}

///|
/// Namespace of [DeclareInd] functions whose names clash in the package.
pub enum DeclareInd {}

///|
/// Namespace of [DeclareInd.Internal] (for legacy support, do not use).
pub enum DeclareIndInternal {}

// Declaration of inductive blocks ------------------------------------------

///|
fn dind_declare_inductive_argument_scopes(
  kn : @kernel.KerName,
  mie : @kernel.MutualInductiveEntry,
) -> Unit raise {
  for i, ind in mie.mind_entry_inds {
    let ind_i : @kernel.Inductive = { mind: kn, idx: i, }
    @interp.declare_ref_arguments_scope(IndRef(ind_i))
    for j = 1; j <= ind.mind_entry_consnames.length(); j = j + 1 {
      @interp.declare_ref_arguments_scope(ConstructRef({ ind: ind_i, idx: j, }))
    }
  }
}

///|
/// [inductive_obj]: for each block, name of the type + name of
/// constructors.
struct InductiveObj {
  ind_names : @list.List[(Lident, @list.List[Lident])]
}

///|
fn dind_inductive_names(
  sp : @library.FullPath,
  kn : @kernel.KerName,
  obj : InductiveObj,
) -> @list.List[(@lib.Loc?, @library.FullPath, @kernel.GlobRef)] {
  let (dp, _) = @library.repr_path(sp)
  let kn = @library.Global::mind_of_kn(kn)
  let mut names : @list.List[(@lib.Loc?, @library.FullPath, @kernel.GlobRef)] = @list.List([],
  )
  let mut n = 0
  for entry in obj.ind_names {
    let (typename, consnames) = entry
    let ind_p : @kernel.Inductive = { mind: kn, idx: n, }
    let mut p = 1
    for cons in consnames {
      let sp = @library.make_path(dp, cons.v)
      names = names.prepend(
        (cons.loc, sp, ConstructRef({ ind: ind_p, idx: p, })),
      )
      p = p + 1
    }
    let sp = @library.make_path(dp, typename.v)
    names = names.prepend((typename.loc, sp, IndRef(ind_p)))
    n = n + 1
  }
  names
}

///|
fn dind_load_inductive(
  i : Int32,
  o : ((@library.FullPath, @kernel.KerName), InductiveObj),
) -> Unit raise {
  let ((sp, kn), obj) = o
  let names = dind_inductive_names(sp, kn, obj)
  for x in names {
    let (loc, sp, gr) = x
    @library.Nametab::push(Until(i), sp, gr)
    match loc {
      Some(loc) => @library.Nametab::set_cci_src_loc(TrueGlobal(gr), loc)
      None => ()
    }
  }
}

///|
fn dind_open_inductive(
  i : Int32,
  o : ((@library.FullPath, @kernel.KerName), InductiveObj),
) -> Unit raise {
  let ((sp, kn), obj) = o
  let names = dind_inductive_names(sp, kn, obj)
  for x in names {
    let (_, sp, gr) = x
    @library.Nametab::push(Exactly(i), sp, gr)
  }
}

///|
fn dind_cache_inductive(
  o : ((@library.FullPath, @kernel.KerName), InductiveObj),
) -> Unit raise {
  // Until 1 and Exactly 1 are equivalent so no need to open_inductive
  dind_load_inductive(1, o)
}

///|
/// [objInductive]
let dind_obj_inductive : @clib.DynTag[(String, InductiveObj)] = @library.declare_named_object_full({
    ..@library.default_object("INDUCTIVE"),
    cache_function: dind_cache_inductive,
    load_function: (i, o) => dind_load_inductive(i, o),
    open_function: @library.filtered_open((
      i : Int32,
      o : ((@library.FullPath, @kernel.KerName), InductiveObj),
    ) => dind_open_inductive(i, o)),
    classify_function: _ => Substitute,
    subst_function: @library.ident_subst_function,
    discharge_function: names => Some(names),
  },
)

///|
fn dind_in_inductive(v : (String, InductiveObj)) -> @library.Obj {
  @clib.Dyn::inj(v, dind_obj_inductive)
}

///|
fn dind_cache_prim(p : (@kernel.ProjRepr, @kernel.KerName)) -> Unit {
  @pretyping.PrimitiveProjections::register(p.0, p.1)
}

///|
/// [inPrim]
let dind_in_prim : ((@kernel.ProjRepr, @kernel.KerName)) -> @library.Obj = @library.declare_object({
    ..@library.default_object("PRIMPROJS"),
    cache_function: p => dind_cache_prim(p),
    load_function: (_, p) => dind_cache_prim(p),
    subst_function: (subst, p) => {
      (@kernel.subst_proj_repr(subst, p.0), @kernel.subst_constant(subst, p.1))
    },
    classify_function: _ => Substitute,
    discharge_function: p => {
      Some((@library.Global::discharge_proj_repr(p.0), p.1))
    },
  },
)

///|
/// [DeclareInd.declare_primitive_projection p c]
pub fn declare_primitive_projection(
  p : @kernel.ProjRepr,
  c : @kernel.KerName,
) -> Unit raise {
  @library.Lib::add_leaf(dind_in_prim((p, c)))
}

///|
fn dind_feedback_axiom() -> Unit {
  @lib.Feedback::feedback(AddedAxiom)
}

///|
fn dind_is_unsafe_typing_flags() -> Bool {
  let flags = @library.Global::env().typing_flags()
  !(flags.check_universes && flags.check_guarded && flags.check_positive)
}

///|
/// [declare_mind ?typing_flags ~indlocs mie]: for initial declaration.
fn dind_declare_mind(
  typing_flags? : @kernel.TypingFlags,
  indlocs~ : Indlocs,
  mie : @kernel.MutualInductiveEntry,
) -> (@kernel.KerName, @kernel.NotPrimRecordReason?) raise {
  let id = if mie.mind_entry_inds.length() > 0 {
    mie.mind_entry_inds[0].mind_entry_typename
  } else {
    @lib.CErrors::anomaly(
      @lib.str("cannot declare an empty list of inductives."),
    )
  }
  let indlocs = indlocs.to_array()
  let map_names = (i : Int32, mip : @kernel.OneInductiveEntry) => {
    let (typloc, conslocs) = if indlocs.length() <= i {
      (None, @list.List([]))
    } else {
      indlocs[i]
    }
    let typloc = if typloc is Some(_) {
      typloc
    } else {
      @lib.Loc::get_current_command_loc()
    }
    let typ = @lib.CAst::make(mip.mind_entry_typename, loc?=typloc)
    let conslocs = conslocs.to_array()
    let map_cons = (j : Int32, na : String) => {
      let consloc = if conslocs.length() <= j { None } else { conslocs[j] }
      let consloc = if consloc is Some(_) { consloc } else { typloc }
      @lib.CAst::make(na, loc?=consloc)
    }
    let consl = @list.List(
      mip.mind_entry_consnames.mapi((j, na) => map_cons(j, na)),
    )
    (typ, consl)
  }
  let names = @list.List(
    mie.mind_entry_inds.mapi((i, mip) => map_names(i, mip)),
  )
  let check_exists = (id : String) => {
    if @interp.variable_exists(id) || @library.Global::exists_objlabel(id) {
      raise AlreadyDeclared(None, id)
    }
  }
  for x in names {
    let (typ, cons) = x
    check_exists(typ.v)
    for c in cons {
      check_exists(c.v)
    }
  }
  let (mind, why_not_prim_record) = @library.Global::add_mind(
    typing_flags?,
    id,
    mie,
  )
  @library.Lib::add_leaf(dind_in_inductive((id, { ind_names: names, })))
  @engine.add_template_default_univs(@library.Global::env(), mind)
  if dind_is_unsafe_typing_flags() {
    dind_feedback_axiom()
  }
  @interp.declare_mib_implicits(mind)
  dind_declare_inductive_argument_scopes(mind, mie)
  (mind, why_not_prim_record)
}

///|
fn dind_is_recursive_constructor(
  lift : Int32,
  n : Int32,
  typ : @kernel.Constr,
) -> Bool {
  match typ {
    Prod(_, arg, rest) =>
      !@kernel.noccur_between(lift, n, arg) ||
      dind_is_recursive_constructor(lift + 1, n, rest)
    LetIn(_, _, _, rest) => dind_is_recursive_constructor(lift + 1, n, rest)
    _ => false
  }
}

///|
fn dind_is_recursive(mie : @kernel.MutualInductiveEntry) -> Bool {
  let nind = mie.mind_entry_inds.length()
  let nparams = mie.mind_entry_params.length()
  mie.mind_entry_inds
  .iter()
  .any(ind => {
    ind.mind_entry_lc
    .iter()
    .any(t => dind_is_recursive_constructor(nparams + 1, nind, t))
  })
}

///|
fn dind_explain_not_prim_record(
  reason : @kernel.NotPrimRecordReason,
) -> @lib.Pp {
  match reason {
    MustNotBeSquashed => @lib.strbrk("it is squashed")
    MustHaveRelevantProj =>
      @lib.strbrk("it is not in SProp but all projections may be irrelevant")
    MustHaveProj => @lib.strbrk("it has no projections")
    MustNotHaveAnonProj => @lib.strbrk("it has an anonymous projection")
  }
}

///|
let dind_warn_non_primitive_record : @lib.WarnMsg[
  (@kernel.KerName, @kernel.NotPrimRecordReason),
] = @lib.CWarnings::create(
  name="non-primitive-record",
  category=@lib.CoreCategories::records(),
  x => {
    let (mind, why_not_prim_record) = x
    let pr_ind = @library.Nametab::pr_global_env(
      @sorted_set.SortedSet::empty(),
      IndRef({ mind, idx: 0, }),
    ) catch {
      _ => abort("DeclareInd: pr_global_env: Not_found")
    }
    @lib.hov(
      0,
      @lib.str("The record ") +
      pr_ind +
      @lib.strbrk(" could not be defined as a primitive record because ") +
      dind_explain_not_prim_record(why_not_prim_record) +
      @lib.str("."),
    )
  },
)

///|
fn dind_minductive_message(l : @list.List[String]) -> @lib.Pp raise {
  match l {
    Empty => @lib.user_err(@lib.str("No inductive definition."))
    More(x, tail=Empty) => @lib.str(x) + @lib.str(" is defined")
    l =>
      @lib.hov(
        0,
        @lib.prlist_with_sep(@lib.pr_comma, @lib.str, l) +
        @lib.spc() +
        @lib.str("are defined"),
      )
  }
}

///|
/// [default_prop_dep_elim] (option "Dependent Proposition Eliminators")
let dind_default_prop_dep_elim : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Dependent", "Proposition", "Eliminators"],
  value=false,
) catch {
  e =>
    abort(
      "DeclareInd: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [DeclareInd.schemes_attr]: the attribute [schemes={default,none}].
pub let schemes_attr : Attribute[DeclareSchemes] = Attributes::map(
  (o : DeclareSchemes?) => o.unwrap_or(DefaultSchemes),
  key_value_attribute(key="schemes", values=[
    ("default", DefaultSchemes),
    ("none", NoSchemes),
  ]),
)

///|
/// Replace the unification levels of a monomorphic (or template) inductive
/// by the global levels of its universe entry.
fn dind_globalize_mie(
  subst : @sorted_map.SortedMap[@kernel.Level, @kernel.Level],
  mie : @kernel.MutualInductiveEntry,
) -> @kernel.MutualInductiveEntry {
  let subst = @kernel.SortLevelSubst::of_levels(subst)
  let glob = (c : @kernel.Constr) => @kernel.subst_univs_level_constr(subst, c)
  let mind_entry_universes : @kernel.InductiveUniversesEntry = match
    mie.mind_entry_universes {
    Monomorphic_ind_entry | Polymorphic_ind_entry(_) as e => e
    Template_ind_entry(uctx~, default_univs~) => {
      let uctx = {
        ..uctx,
        constraints: @kernel.subst_poly_constraints(subst, uctx.constraints),
      }
      let default_univs = @kernel.subst_sort_level_instance(
        subst, default_univs,
      )
      Template_ind_entry(uctx~, default_univs~)
    }
  }
  {
    ..mie,
    mind_entry_params: {
      decls: mie.mind_entry_params.decls.map(d => d.map(glob)),
    },
    mind_entry_inds: mie.mind_entry_inds.map(ind => {
      ..ind,
      mind_entry_arity: glob(ind.mind_entry_arity),
      mind_entry_lc: ind.mind_entry_lc.map(glob),
    }),
    mind_entry_universes,
  }
}

///|
/// [DeclareInd.declare_mutual_inductive_with_eliminations ?typing_flags
/// ?indlocs ?default_dep_elim ?schemes ?all_depth ~poly mie ubinders impls]:
/// [poly] is the polymorphic status of the automatically declared schemes,
/// *not* of the inductive type; [ubinders] are the global universes,
/// including the template default instance.
pub fn declare_mutual_inductive_with_eliminations(
  typing_flags? : @kernel.TypingFlags,
  indlocs~ : Indlocs = @list.List([]),
  default_dep_elim? : @list.List[DefaultDepElim],
  schemes~ : DeclareSchemes = DefaultSchemes,
  all_depth? : Int32,
  poly~ : @engine.PolyFlags,
  mie : @kernel.MutualInductiveEntry,
  ubinders : @engine.NamedUniversesEntry,
  impls : @list.List[OneInductiveImpls],
) -> @kernel.KerName raise {
  let mie = match ubinders.0 {
    MonomorphicEntry(_, subst) => dind_globalize_mie(subst, mie)
    PolymorphicEntry(_) => mie
  }
  // spiwack: raises an error if the structure is supposed to be
  // non-recursive, but isn't
  match mie.mind_entry_finite {
    BiFinite => {
      if dind_is_recursive(mie) {
        if mie.mind_entry_record is Some(_) {
          @lib.user_err(
            @lib.strbrk(
              "Records declared with the keywords Record or Structure cannot be recursive. You can, however, define recursive records using the Inductive or CoInductive command.",
            ),
          )
        } else {
          @lib.user_err(
            @lib.strbrk(
              "Types declared with the keyword Variant cannot be recursive. Recursive types are defined with the Inductive and CoInductive command.",
            ),
          )
        }
      }
      if mie.mind_entry_inds.length() != 1 {
        if mie.mind_entry_record is Some(_) {
          @lib.user_err(
            @lib.strbrk(
              "Keywords Record and Structure are to define a single type at once.",
            ),
          )
        } else {
          @lib.user_err(
            @lib.strbrk("Keyword Variant is to define a single type at once."),
          )
        }
      }
    }
    _ => ()
  }
  let names = @list.List(mie.mind_entry_inds.map(e => e.mind_entry_typename))
  let (mind, why_not_prim_record) = dind_declare_mind(
    typing_flags?,
    indlocs~,
    mie,
  )
  match why_not_prim_record {
    Some(why_not_prim_record) =>
      dind_warn_non_primitive_record.warn((mind, why_not_prim_record))
    None => ()
  }
  match ubinders.0 {
    PolymorphicEntry(_) => ()
    MonomorphicEntry(ctx, _) =>
      add_constraint_source(IndRef({ mind, idx: 0, }), ctx)
  }
  declare_univ_binders(IndRef({ mind, idx: 0, }), ubinders)
  for i, x in impls {
    let (indimpls, constrimpls) = x
    let ind : @kernel.Inductive = { mind, idx: i, }
    let gr : @kernel.GlobRef = IndRef(ind)
    @interp.maybe_declare_manual_implicits(false, gr, indimpls)
    for j, impls in constrimpls {
      @interp.maybe_declare_manual_implicits(
        false,
        ConstructRef({ ind, idx: j + 1, }),
        impls,
      )
    }
  }
  // Compute which inductive blocks can be eliminated dependently, and store it
  match default_dep_elim {
    None => ()
    Some(defaults) =>
      for i, default in defaults {
        let prop_but_default_dep_elim = match default {
          PropButDepElim => true
          DefaultElim =>
            (dind_default_prop_dep_elim.get)() &&
            ({
              let (_, mip) = @library.Global::lookup_inductive({ mind, idx: i, })
              mip.mind_sort.is_prop()
            })
        }
        if prop_but_default_dep_elim {
          @tactics.declare_prop_but_default_dependent_elim({ mind, idx: i, })
        }
      }
  }
  let msg = dind_minductive_message(names)
  @lib.Flags::if_verbose(x => @lib.Feedback::msg_info(x), msg)
  let indlocs = indlocs.map(x => x.0)
  let locmap = @tactics.Locmap::make(mind, indlocs)
  match schemes {
    NoSchemes => ()
    DefaultSchemes =>
      if mie.mind_entry_private is Some(_) {
        ()
      } else {
        let declare_mind : DeclareMindFunction = (all_depth, poly, entry, univs) => {
          declare_mutual_inductive_with_eliminations(
            typing_flags?,
            all_depth?,
            poly~,
            entry,
            univs,
            @list.List([]),
          )
        }
        declare_default_schemes(all_depth?, poly~, declare_mind~, mind, locmap~)
      }
  }
  mind
}

///|
/// [DeclareInd.do_scheme_all id strpos]: create the All predicate with its
/// theorem all_forall.
pub fn DeclareInd::do_scheme_all(
  id : @interp.OrByNotation[@library.Qualid],
  strpos : @list.List[String]?,
) -> Unit raise {
  let declare_mind : DeclareMindFunction = (all_depth, poly, entry, univs) => {
    declare_mutual_inductive_with_eliminations(
      all_depth?,
      poly~,
      entry,
      univs,
      @list.List([]),
    )
  }
  do_scheme_all(user_call_scheme=true, declare_mind~, id, strpos)
}

///|
/// [DeclareInd.Internal.objInductive]
pub fn DeclareIndInternal::obj_inductive() -> @clib.DynTag[
  (String, InductiveObj),
] {
  dind_obj_inductive
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(dind_obj_inductive)
  @clib.keep_alive(dind_in_prim)
  @clib.keep_alive(dind_warn_non_primitive_record)
  @clib.keep_alive(dind_default_prop_dep_elim)
}
