// Port of vernac/record.ml (+ record.mli): declaration of records,
// structures and type classes ([Record], [Structure], [Class]): the
// interpretation of the parameters and fields, the declaration of the
// underlying inductive type (or of the constant of a definitional class),
// of the projections (as coercions, instances, canonical projections) and
// of the structure ([Structures.Structure]) and type class information.
// The module is split into record.mbt (the [Data] types, options,
// projections, the STRUCTURE libobject, [Internal], existing classes) and
// record_part2.mbt (interpretation of the fields, [RecordEntry], [Ast],
// [Record_decl], declaration of structures and classes,
// [definition_structure]).
//
// Names:
// - [Data.coercion_flags], [Data.instance_flags], [Data.projection_flags],
//   [Data.t] are [RecordCoercionFlags], [RecordInstanceFlags],
//   [RecordProjectionFlags], [RecordData]; [Ast.t] is [RecordAst];
//   [RecordEntry.one_ind_info] is [RecordOneIndInfo], [RecordEntry.t] is
//   [RecordEntry]; [Record_decl.t] is [RecordDecl]; the functions of
//   [Internal] are in the namespace [RecordInternal::].
// - Private helpers and types carry the prefix [rec_] / [Rec].
//
// Deviations:
// - The private exception [NotDefinable] is the private suberror
//   [RecNotDefinable]; the [Exninfo] captured when it is raised is the
//   location of a [@lib.LocatedError] (the only part of the info that is
//   observable here), re-attached when the error is turned into a
//   [UserError] by [warning_or_error].
// - [Cmap] (projection constant -> elimination constraints) is a
//   [@sorted_map.SortedMap] (only looked up, its order is not observable).
// - [assert false], [List.hd []] and the [Invalid_argument] of
//   [List.map2]/[fold_left2]/... on lists of different lengths abort.

// ---------------------------------------------------------------------------
// Data
// ---------------------------------------------------------------------------

///|
/// [Record.Data.coercion_flags]
#derive(Eq, Debug)
pub(all) struct RecordCoercionFlags {
  coe_local : Bool
  coe_reversible : Bool
}

///|
/// [Record.Data.instance_flags]
#derive(Eq, Debug)
pub(all) struct RecordInstanceFlags {
  inst_locality : @library.Locality
  inst_priority : Int32?
}

///|
/// [Record.Data.projection_flags]
#derive(Eq, Debug)
pub(all) struct RecordProjectionFlags {
  pf_coercion : RecordCoercionFlags?
  pf_instance : RecordInstanceFlags?
  pf_canonical : Bool
}

///|
/// [Record.Data.t]
#derive(Eq, Debug)
pub(all) struct RecordData {
  is_coercion : CoercionFlag
  proj_flags : @list.List[RecordProjectionFlags]
}

// ---------------------------------------------------------------------------
// Options
// ---------------------------------------------------------------------------

///|
let rec_typeclasses_strict : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Typeclasses", "Strict", "Resolution"],
  value=false,
) catch {
  e => abort("Record: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
let rec_typeclasses_unique : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Typeclasses", "Unique", "Instances"],
  value=false,
) catch {
  e => abort("Record: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
let rec_typeclasses_default_mode : @library.Getter[@tactics.HintMode] = @library.declare_interpreted_string_option_and_ref(
  s => @tactics.parse_mode(s),
  @tactics.string_of_mode,
  key=["Typeclasses", "Default", "Mode"],
  value=ModeOutput,
) catch {
  e => abort("Record: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

// ---------------------------------------------------------------------------
// Inhabitant names
// ---------------------------------------------------------------------------

///|
/// [Record.canonical_inhabitant_id ~isclass ind_id]: pick a variable name
/// for a record, avoiding names bound in its fields (the name of a class,
/// the name of the record with its first letter lowercased otherwise).
pub fn canonical_inhabitant_id(isclass~ : Bool, ind_id : String) -> String {
  if isclass {
    ind_id
  } else {
    @clib.Unicode::lowercase_first_char(ind_id)
  }
}

///|
/// [add_bound_names_constr names t]: get all names bound at the head of [t].
fn rec_add_bound_names_constr(
  names : @sorted_set.SortedSet[String],
  t : @kernel.Constr,
) -> @sorted_set.SortedSet[String] {
  match t {
    Prod(b, _, t) => {
      let names = match b.name {
        Anonymous => names
        Name(n) => names.insert(n)
      }
      rec_add_bound_names_constr(names, t)
    }
    _ => names
  }
}

///|
/// [bound_names_ind_entry ind]: get all names bound in any record field.
fn rec_bound_names_ind_entry(
  ind : @kernel.OneInductiveEntry,
) -> @sorted_set.SortedSet[String] {
  let ctor = match ind.mind_entry_lc {
    [ctor] => ctor
    _ => abort("Record.bound_names_ind_entry: assert false")
  }
  let (fields, _) = @kernel.decompose_prod_decls(ctor)
  fields.decls.fold(init=@sorted_set.SortedSet::empty(), (names, field) => {
    rec_add_bound_names_constr(names, field.get_type())
  })
}

// ---------------------------------------------------------------------------
// Projections
// ---------------------------------------------------------------------------

///|
/// [record_error]
priv enum RecRecordError {
  MissingProj(String, @list.List[String])
  BadTypedProj(String, @kernel.Env, @kernel.TypeErrorKind)
}

///|
/// [exception NotDefinable of record_error]
priv suberror RecNotDefinable {
  RecNotDefinable(RecRecordError)
}

///|
/// [warn_cannot_define_projection]
let rec_warn_cannot_define_projection : @lib.WarnMsg[@lib.Pp] = @lib.CWarnings::create(
  name="cannot-define-projection",
  category=@lib.CoreCategories::records(),
  msg => @lib.hov(0, msg),
)

///|
/// [arity_error]
priv enum RecArityError {
  NonInformativeToInformative
}

///|
/// [error_elim_explain kp ki]
fn rec_error_elim_explain(
  kp : @kernel.Quality,
  ki : @kernel.Quality,
) -> RecArityError? {
  match (kp, ki) {
    (QConstant(QType), QConstant(QProp)) => Some(NonInformativeToInformative)
    _ => None
  }
}

///|
/// [warning_or_error ?loc ~info flags indsp err]: if a projection is not
/// definable, we throw an error if the user asked it to be a coercion or
/// instance. Otherwise, we just print a warning. The user might still want
/// to name the field of the record. [info_loc] is the location carried by
/// the [Exninfo] of the [NotDefinable] exception.
fn rec_warning_or_error(
  loc? : @lib.Loc,
  info_loc? : @lib.Loc,
  flags : RecordProjectionFlags,
  indsp : @kernel.Inductive,
  err : RecRecordError,
) -> Unit raise {
  let st = match err {
    MissingProj(fi, projs) => {
      let (s, have) = if projs.length() > 1 {
        ("s", "were")
      } else {
        ("", "was")
      }
      @lib.str(fi) +
      @lib.strbrk(" cannot be defined because the projection") +
      @lib.str(s) +
      @lib.spc() +
      @lib.prlist_with_sep(@lib.pr_comma, @lib.str, projs) +
      @lib.spc() +
      @lib.str(have) +
      @lib.strbrk(" not defined.")
    }
    BadTypedProj(fi, env, te) => {
      let err = match te {
        ElimArity(_, _, _, Some(s)) =>
          rec_error_elim_explain(
            s.quality(),
            @pretyping.elim_sort(@library.Global::lookup_inductive(indsp)).quality(),
          )
        _ => None
      }
      match err {
        Some(NonInformativeToInformative) => {
          let pr_ind = @printing.pr_inductive(@library.Global::env(), indsp)
          @lib.str(fi) +
          @lib.strbrk(" cannot be defined because it is informative and ") +
          pr_ind +
          @lib.strbrk(" is not.")
        }
        None => {
          let expl = explain_type_error(
            env,
            @engine.EvarMap::from_env(env),
            @pretyping.of_type_error(te),
          )
          @lib.str(fi) +
          @lib.str(" cannot be defined because it is not typable:") +
          @lib.spc() +
          expl
        }
      }
    }
  }
  // XXX flags.pf_canonical?
  if flags.pf_coercion is Some(_) || flags.pf_instance is Some(_) {
    let loc = match loc {
      Some(_) => loc
      None => info_loc
    }
    @lib.user_err(loc?, st)
  }
  rec_warn_cannot_define_projection.warn(loc?, @lib.hov(0, st))
}

///|
/// [field_status]
priv enum RecFieldStatus {
  NoProjection(@kernel.Name)
  Projection(@kernel.Constr)
}

///|
/// [subst_projection fid l c]: replaces previous projection bodies in the
/// current projection. Undefined projections are collected and, if at least
/// one undefined projection occurs in the body of the current projection,
/// the latter cannot be defined. [c] is defined in the context
/// [[params;fields]] and [l] is an instance of [[fields]] defined in the
/// context [[params;x:ind]].
fn rec_subst_projection(
  fid : String,
  l : @list.List[RecFieldStatus],
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let lv = l.length()
  let bad_projs : Array[String] = []
  let c1 = @kernel.lift(1, c) // to get [c] defined in ctxt [[params;fields;x:ind]]
  let c2 = rec_subst_projection_rec(fid, l, lv, bad_projs, 0, c1)
  if !bad_projs.is_empty() {
    raise RecNotDefinable(
      MissingProj(fid, @list.List::from_iter(bad_projs.iter())),
    )
  }
  c2
}

///|
/// [substrec] of [subst_projection]; [bad_projs] collects the missing
/// projections in the order OCaml's [List.rev !bad_projs] gives.
fn rec_subst_projection_rec(
  fid : String,
  l : @list.List[RecFieldStatus],
  lv : Int32,
  bad_projs : Array[String],
  depth : Int32,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  match c {
    Rel(k) =>
      // We are in context [[params;fields;x:ind;...depth...]]
      if k <= depth + 1 {
        c
      } else if k - depth - 1 <= lv {
        match l.nth(k - depth - 2) {
          Some(Projection(t)) => @kernel.lift(depth, t)
          Some(NoProjection(Name(id))) => {
            bad_projs.push(id)
            Rel(k)
          }
          Some(NoProjection(Anonymous)) =>
            @lib.user_err(
              @lib.str("Field ") +
              @lib.str(fid) +
              @lib.str(" depends on the ") +
              @lib.pr_nth(k - depth - 1) +
              @lib.str(" field which has no name."),
            )
          None => abort("Record.subst_projection: List.nth")
        }
      } else {
        Rel(k - lv)
      }
    _ => {
      let g : (Int32) -> Int32 raise = d => d + 1
      @kernel.map_with_binders(
        g,
        (d, c) => rec_subst_projection_rec(fid, l, lv, bad_projs, d, c),
        depth,
        c,
      )
    }
  }
}

///|
/// [instantiate_possibly_recursive_type ind u ntypes paramdecls fields]
fn rec_instantiate_possibly_recursive_type(
  ind : @kernel.KerName,
  u : @kernel.Instance,
  ntypes : Int32,
  paramdecls : @kernel.RelContext,
  fields : @kernel.RelContext,
) -> @kernel.RelContext {
  let subst : Array[@kernel.Constr] = []
  for i in 1..<=paramdecls.length() {
    subst.push(Rel(i))
  }
  for i in 0..<ntypes {
    subst.push(Ind({ mind: ind, idx: ntypes - i - 1, }, u))
  }
  @engine.Vars::substl_rel_context(subst, fields)
}

///|
/// [declare_proj_coercion_instance ~flags ref from]: declare the projection
/// [ref] over [from] a coercion or a typeclass instance according to
/// [flags].
fn rec_declare_proj_coercion_instance(
  flags~ : RecordProjectionFlags,
  ref_ : @kernel.GlobRef,
  from : @kernel.GlobRef,
) -> Unit raise {
  match flags.pf_coercion {
    None => ()
    Some({ coe_local: local_, coe_reversible: reversible, }) => {
      let cl = class_of_global(from)
      try_add_new_coercion_with_source(ref_, local_~, reversible~, source=cl)
    }
  }
  match flags.pf_instance {
    None => ()
    Some({ inst_locality, inst_priority, }) => {
      let env = @library.Global::env()
      let sigma = @engine.EvarMap::from_env(env)
      let info : @pretyping.HintInfo = {
        hint_priority: inst_priority,
        hint_pattern: None,
      }
      declare_instance(warn=true, env, sigma, Some(info), inst_locality, ref_)
    }
  }
}

///|
/// [collect_elim_cstrs elim_cstrs_map proj_type]: collects elimination
/// constraints from other projections that might be referenced in the type
/// of the current projection being built.
fn rec_collect_elim_cstrs(
  elim_cstrs_map : @sorted_map.SortedMap[
    @kernel.KerName,
    @kernel.ElimConstraints,
  ],
  proj_type : @kernel.Constr,
) -> @kernel.ElimConstraints {
  rec_collect_elim_cstrs_fold(
    elim_cstrs_map,
    @sorted_set.SortedSet::empty(),
    proj_type,
  )
}

///|
fn rec_collect_elim_cstrs_fold(
  elim_cstrs_map : @sorted_map.SortedMap[
    @kernel.KerName,
    @kernel.ElimConstraints,
  ],
  elim_cstrs : @kernel.ElimConstraints,
  c : @kernel.Constr,
) -> @kernel.ElimConstraints {
  match c {
    Const(c, _) =>
      match elim_cstrs_map.get(c) {
        None => elim_cstrs
        Some(c_elim_cstrs) => elim_cstrs.union(c_elim_cstrs)
      }
    _ =>
      @kernel.fold_constr(
        (acc, c) => rec_collect_elim_cstrs_fold(elim_cstrs_map, acc, c),
        elim_cstrs,
        c,
      )
  }
}

///|
/// [check_add_elimination_constraints ~primitive univs elim_cstrs_map
/// record_quality proj_typ]: checks whether the record's quality can be
/// eliminated into the projection's quality. If not, then it adds the
/// elimination constraint.
fn rec_check_add_elimination_constraints(
  primitive~ : Bool,
  univs : @engine.NamedUniversesEntry,
  elim_cstrs_map : @sorted_map.SortedMap[
    @kernel.KerName,
    @kernel.ElimConstraints,
  ],
  record_quality : @kernel.Quality,
  proj_typ : @kernel.Constr,
) -> (@engine.NamedUniversesEntry, @kernel.ElimConstraints?) raise {
  // When the record has primitive projections, then the constraints are
  // added to the record itself, not to the projections
  if primitive {
    (univs, None)
  } else {
    let (entry, binders) = univs
    let env = @library.Global::env()
    let evd = @engine.EvarMap::from_env(env)
    let proj_quality = @engine.ESorts::quality(
      evd,
      @pretyping.get_sort_of(env, evd, proj_typ),
    )
    let qgraph = env.qualities()
    let qgraph = qgraph.add_quality_lenient(record_quality)
    let qgraph = qgraph.add_quality_lenient(proj_quality)
    if qgraph.eliminates_to(record_quality, proj_quality) {
      (univs, None)
    } else {
      let (entry, new_field_elim_cstrs) = match entry {
        PolymorphicEntry(uctx) => {
          let new_elim_cstr : @kernel.ElimConstraint = {
            left: record_quality,
            right: proj_quality,
          }
          let { elims: elim_cstrs, univs: univ_cstrs, } = uctx.constraints
          let related_elim_cstrs = rec_collect_elim_cstrs(
            elim_cstrs_map, proj_typ,
          )
          let elim_cstrs1 = elim_cstrs.insert(new_elim_cstr)
          let elim_cstrs1 = related_elim_cstrs.union(elim_cstrs1)
          let uctx1 = @kernel.UContext::make(uctx.names, uctx.instance, {
            elims: elim_cstrs1,
            univs: univ_cstrs,
          })
          (@engine.UniversesEntry::PolymorphicEntry(uctx1), Some(elim_cstrs1))
        }
        _ => (entry, None)
      }
      ((entry, binders), new_field_elim_cstrs)
    }
  }
}

///|
/// [build_named_proj]: builds and _declares_ a named projection. It also
/// handles declaring the implicit arguments, coercion status, etc... of the
/// projection.
fn rec_build_named_proj(
  primitive~ : Bool,
  flags~ : RecordProjectionFlags,
  univs~ : @engine.NamedUniversesEntry,
  uinstance~ : @kernel.Instance,
  kind~ : @interp.DefinitionObjectKind,
  env : @kernel.Env,
  paramdecls : @kernel.RelContext,
  paramargs : @list.List[@kernel.Constr],
  decl : @kernel.RelDecl,
  impls : @interp.ManualImplicits,
  lfid : @lib.CAst[String],
  subst : @list.List[RecFieldStatus],
  nfi : Int32,
  ti : @kernel.Constr,
  i : Int32,
  indsp : @kernel.Inductive,
  mib : @kernel.MutualInductiveBody,
  lifted_fields : @kernel.RelContext,
  x : @kernel.BinderAnnot,
  rp : @kernel.Constr,
  record_quality : @kernel.Quality,
  elim_cstrs_map : @sorted_map.SortedMap[
    @kernel.KerName,
    @kernel.ElimConstraints,
  ],
) -> (
  @sorted_map.SortedMap[@kernel.KerName, @kernel.ElimConstraints],
  @kernel.KerName?,
  Int32,
  @list.List[RecFieldStatus],
) raise {
  let fid = lfid.v
  let loc = lfid.loc
  let ccl = rec_subst_projection(fid, subst, ti)
  let (body, p_opt) = match decl {
    LocalDef(_, ci, _) => (rec_subst_projection(fid, subst, ci), None)
    LocalAssum({ relevance: rci, .. }, _) =>
      // [ccl] is defined in context [params;x:rp]
      // [ccl'] is defined in context [params;x:rp;x:rp]
      if primitive {
        let p : @kernel.ProjRepr = {
          ind: indsp,
          npars: mib.mind_nparams,
          arg: i,
        }
        (
          @kernel.Constr::Proj({ repr: p, unfolded: false, }, rci, Rel(1)),
          Some((p, rci)),
        )
      } else {
        let ccl1 = @kernel.liftn(1, 2, ccl)
        let p = @kernel.Constr::Lambda(x, @kernel.lift(1, rp), ccl1)
        let branch = @kernel.it_mk_lambda_or_letin(Rel(nfi), lifted_fields)
        let ci = @pretyping.make_case_info(env, indsp, LetStyle)
        // Record projections are always NoInvert because they're at
        // constant relevance
        let (ci, u, pms, p, iv, c, br) = @kernel.contract_case(env, {
          ci,
          ret: p,
          ret_relevance: rci,
          invert: NoInvert,
          scrutinee: Rel(1),
          branches: [branch],
        })
        (@kernel.Constr::Case(ci, u, pms, p, iv, c, br), None)
      }
  }
  let proj = @kernel.it_mk_lambda_or_letin(Lambda(x, rp, body), paramdecls)
  let proj_typ = @kernel.it_mk_prod_or_letin(Prod(x, rp, ccl), paramdecls)
  let (univs, new_field_elim_cstrs) = match decl {
    // A local def might need previous elim constraints but it doesn't
    // introduce new ones
    LocalDef(_) => (univs, None)
    LocalAssum(_) =>
      rec_check_add_elimination_constraints(
        primitive~,
        univs,
        elim_cstrs_map,
        record_quality,
        proj_typ,
      )
  }
  let entry = definition_entry(univs~, types=proj_typ, proj)
  let kind = @interp.LogicalKind::IsDefinition(kind)
  let kn = declare_constant(
    // XXX more precise loc
    loc?,
    name=fid,
    kind~,
    DefinitionEntry(entry),
  ) catch {
    e =>
      match @lib.Loc::strip(e) {
        @kernel.TypeError(ctx, te) if !primitive =>
          @lib.Loc::raise_with_loc(
            RecNotDefinable(BadTypedProj(fid, ctx, te)),
            loc?=@lib.Loc::get_loc(e),
          )
        _ => raise e
      }
  }
  let elim_cstrs_map = match new_field_elim_cstrs {
    None => elim_cstrs_map
    Some(elim_cstrs) => elim_cstrs_map.insert(kn, elim_cstrs)
  }
  definition_message(fid)
  let term = match p_opt {
    Some((p, r)) => {
      declare_primitive_projection(p, kn)
      @kernel.Constr::Proj({ repr: p, unfolded: false, }, r, Rel(1))
    }
    None => {
      // Rel 1 refers to "x"
      let proj_args = paramargs.concat(@list.List::singleton(Rel(1)))
      match decl {
        LocalDef(_) if primitive => body
        _ => @engine.applist(Const(kn, uinstance), proj_args)
      }
    }
  }
  let refi = @kernel.GlobRef::ConstRef(kn)
  @interp.maybe_declare_manual_implicits(false, refi, impls)
  rec_declare_proj_coercion_instance(flags~, refi, IndRef(indsp))
  let i = if decl.is_local_assum() { i + 1 } else { i }
  (elim_cstrs_map, Some(kn), i, subst.prepend(Projection(term)))
}

///|
/// The accumulator of [build_proj]:
/// [(elim_cstrs_map, nfi, i, kinds, subst)].
priv struct RecProjAcc {
  elim_cstrs_map : @sorted_map.SortedMap[
    @kernel.KerName,
    @kernel.ElimConstraints,
  ]
  nfi : Int32
  i : Int32
  kinds : @list.List[@pretyping.StructureProjection]
  subst : @list.List[RecFieldStatus]
}

///|
/// [build_proj]: builds a projection for each field, or skips if the field
/// is anonymous, i.e. [_ : t].
fn rec_build_proj(
  env : @kernel.Env,
  mib : @kernel.MutualInductiveBody,
  indsp : @kernel.Inductive,
  primitive : Bool,
  x : @kernel.BinderAnnot,
  rp : @kernel.Constr,
  lifted_fields : @kernel.RelContext,
  paramdecls : @kernel.RelContext,
  paramargs : @list.List[@kernel.Constr],
  record_quality : @kernel.Quality,
  uinstance~ : @kernel.Instance,
  kind~ : @interp.DefinitionObjectKind,
  univs~ : @engine.NamedUniversesEntry,
  acc : RecProjAcc,
  flags : RecordProjectionFlags,
  loc : @lib.Loc?,
  decl : @kernel.RelDecl,
  impls : @interp.ManualImplicits,
) -> RecProjAcc raise {
  let { elim_cstrs_map, nfi, i, kinds, subst, } = acc
  let fi = decl.name()
  let ti = decl.get_type()
  let (elim_cstrs_map, sp_proj, i, subst) = match fi {
    Anonymous => (elim_cstrs_map, None, i, subst.prepend(NoProjection(fi)))
    Name(fid) => {
      let fid = @lib.CAst::make(loc?, fid)
      rec_build_named_proj(
        primitive~,
        flags~,
        univs~,
        uinstance~,
        kind~,
        env,
        paramdecls,
        paramargs,
        decl,
        impls,
        fid,
        subst,
        nfi,
        ti,
        i,
        indsp,
        mib,
        lifted_fields,
        x,
        rp,
        record_quality,
        elim_cstrs_map,
      ) catch {
        e =>
          match @lib.Loc::strip(e) {
            RecNotDefinable(why) => {
              rec_warning_or_error(
                loc?,
                info_loc?=@lib.Loc::get_loc(e),
                flags,
                indsp,
                why,
              )
              (elim_cstrs_map, None, i, subst.prepend(NoProjection(fi)))
            }
            _ => raise e
          }
      }
    }
  }
  {
    elim_cstrs_map,
    nfi: nfi - 1,
    i,
    kinds: kinds.prepend({
      proj_name: fi,
      proj_true: decl.is_local_assum(),
      proj_canonical: flags.pf_canonical,
      proj_body: sp_proj,
    }),
    subst,
  }
}

///|
/// [declare_projections indsp ~kind ~inhabitant_id flags ?fieldlocs
/// fieldimpls]: prepares the common context for all record projections and
/// then calls [build_proj] for each one.
fn rec_declare_projections(
  indsp : @kernel.Inductive,
  kind~ : @interp.DefinitionObjectKind,
  inhabitant_id~ : String,
  flags : @list.List[RecordProjectionFlags],
  fieldlocs? : @list.List[@lib.Loc?],
  fieldimpls : @list.List[@interp.ManualImplicits],
) -> @list.List[@pretyping.StructureProjection] raise {
  let env = @library.Global::env()
  let (mib, mip) = @library.Global::lookup_inductive(indsp)
  let (nq, nu) = @kernel.inductive_polymorphic_context(mib).size()
  let uinstance = @kernel.Instance::abstract_instance(nq, nu)
  let univs : @engine.UniversesEntry = match mib.mind_universes {
    Monomorphic =>
      MonomorphicEntry(
        @kernel.empty_context_set,
        @sorted_map.SortedMap::empty(),
      )
    Polymorphic(auctx) => PolymorphicEntry(auctx.repr())
  }
  let univs = (univs, @engine.empty_binders)
  let elim_cstrs_map = @sorted_map.SortedMap::empty()
  let record_quality = mip.mind_sort.quality()
  let (fields, _) = mip.mind_nf_lc[0]
  let fields = fields.firstn(mip.mind_consnrealdecls[0])
  let paramdecls = @kernel.inductive_paramdecls(mib, uinstance)
  let r = @kernel.Constr::Ind(indsp, uinstance)
  let rp = @kernel.mk_app(r, paramdecls.instance(0))
  // def in [[params;x:rp]]
  let paramargs = @list.List::from_iter(paramdecls.instance(1).iter())
  let x : @kernel.BinderAnnot = {
    name: Name(inhabitant_id),
    relevance: @kernel.relevance_of_ind_body(mip, uinstance),
  }
  let fields = rec_instantiate_possibly_recursive_type(
    indsp.mind,
    uinstance,
    @kernel.mind_ntypes(mib),
    paramdecls,
    fields,
  )
  let lifted_fields = @kernel.lift_rel_context(1, fields)
  let primitive = match mip.mind_record {
    PrimRecord(..) => true
    FakeRecord | NotRecord => false
  }
  let fieldlocs = match fieldlocs {
    None => @list.List::from_iter(Array::make(fields.length(), None).iter())
    Some(fieldlocs) => fieldlocs
  }
  let flags = flags.to_array()
  let fieldlocs = fieldlocs.rev().to_array()
  let fields_rev = fields.decls.rev().to_array()
  let fieldimpls = fieldimpls.rev().to_array()
  if flags.length() != fieldlocs.length() ||
    flags.length() != fields_rev.length() ||
    flags.length() != fieldimpls.length() {
    abort("Record.declare_projections: List.fold_left4")
  }
  let mut acc : RecProjAcc = {
    elim_cstrs_map,
    nfi: fields.length(),
    i: 0,
    kinds: @list.List([]),
    subst: @list.List([]),
  }
  for k in 0..<flags.length() {
    acc = rec_build_proj(
      env,
      mib,
      indsp,
      primitive,
      x,
      rp,
      lifted_fields,
      paramdecls,
      paramargs,
      record_quality,
      uinstance~,
      kind~,
      univs~,
      acc,
      flags[k],
      fieldlocs[k],
      fields_rev[k],
      fieldimpls[k],
    )
  }
  acc.kinds.rev()
}

// ---------------------------------------------------------------------------
// The STRUCTURE libobject
// ---------------------------------------------------------------------------

///|
/// [load_structure _ structure]
fn rec_load_structure(_i : Int32, structure : @pretyping.Structure) -> Unit {
  @pretyping.Structure::register(structure)
}

///|
/// [inStruc]
let rec_in_struc : (@pretyping.Structure) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object("STRUCTURE"),
    cache_function: o => rec_load_structure(1, o),
    load_function: (i, o) => rec_load_structure(i, o),
    subst_function: (subst, obj) => @pretyping.Structure::subst(subst, obj),
    classify_function: _ => Substitute,
    discharge_function: x => Some(x),
    rebuild_function: s => {
      @pretyping.Structure::rebuild(@library.Global::env(), s)
    },
  },
)

///|
/// [declare_structure_entry o]
fn rec_declare_structure_entry(o : @pretyping.Structure) -> Unit raise {
  @library.Lib::add_leaf(rec_in_struc(o))
}

// ---------------------------------------------------------------------------
// Internal
// ---------------------------------------------------------------------------

///|
/// [Record.Internal]: implementation internals (used by Elpi upstream).
pub enum RecordInternal {}

///|
/// [Record.Internal.declare_projections indsp ~kind ~inhabitant_id flags
/// ?fieldlocs fieldimpls]
pub fn RecordInternal::declare_projections(
  indsp : @kernel.Inductive,
  kind~ : @interp.DefinitionObjectKind,
  inhabitant_id~ : String,
  flags : @list.List[RecordProjectionFlags],
  fieldlocs? : @list.List[@lib.Loc?],
  fieldimpls : @list.List[@interp.ManualImplicits],
) -> @list.List[@pretyping.StructureProjection] raise {
  rec_declare_projections(
    indsp,
    kind~,
    inhabitant_id~,
    flags,
    fieldlocs?,
    fieldimpls,
  )
}

///|
/// [Record.Internal.declare_structure_entry]
pub fn RecordInternal::declare_structure_entry(
  o : @pretyping.Structure,
) -> Unit raise {
  rec_declare_structure_entry(o)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(rec_typeclasses_strict)
  @clib.keep_alive(rec_typeclasses_unique)
  @clib.keep_alive(rec_typeclasses_default_mode)
  @clib.keep_alive(rec_warn_cannot_define_projection)
  @clib.keep_alive(rec_in_struc)
}
