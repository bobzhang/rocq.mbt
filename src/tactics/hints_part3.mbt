// Port of tactics/hints.ml (part 3: the search table, hint entries, the
// AUTOHINT_DB / AUTOHINT library objects and the [Hint] commands). See the
// header of hints.mbt for the general deviations. Specific to this file:
// * [searchtable_map] raises [@library.NotFound] (OCaml: [Not_found], caught
//   by most callers). [Hintdbmap] (= [String.Map]) is a sorted map with the
//   MoonBit string order; [current_db] (and so [pr_searchtable]) lists the
//   databases in OCaml's [String.compare] order.
// * [failwith] / [Failure _] are MoonBit's builtin [Failure].
// * The [subst_function] of a library object cannot raise: an error raised
//   while substituting a hint (by [subst_pattern] or the [Gentactic]
//   substitution) aborts. Substitution always rebuilds the object (OCaml
//   preserves physical sharing when nothing changes).
// * [hint_locality] is [@library.Locality].

///|
/// [searchtable]
let hints_searchtable : Ref[@sorted_map.SortedMap[String, HintDb]] = @library.Summary::ref_(
  name="searchtable",
  @sorted_map.SortedMap::empty(),
)

///|
/// [searchtable_map name]
pub fn searchtable_map(name : String) -> HintDb raise @library.NotFound {
  match hints_searchtable.val.get(name) {
    Some(db) => db
    None => raise @library.NotFound
  }
}

///|
/// [searchtable_add (name, db)]
pub fn searchtable_add(x : (String, HintDb)) -> Unit {
  let (name, db) = x
  // XXX see #21114
  hints_searchtable.val = hints_searchtable.val.insert(name, db)
}

///|
/// [searchtable_create (name, db)]
fn hints_searchtable_create(x : (String, HintDb)) -> Unit {
  let (name, db) = x
  hints_searchtable.val = hints_searchtable.val.insert(name, db)
}

///|
/// [current_db_names ()]
pub fn current_db_names() -> @sorted_set.SortedSet[String] {
  @sorted_set.SortedSet::from_iter(hints_searchtable.val.keys())
}

///|
/// [current_db ()]: the bindings of the search table, in [String.compare]
/// order.
fn hints_current_db() -> @list.List[(String, HintDb)] {
  let a = hints_searchtable.val.to_array()
  a.sort_by((x, y) => @clib.CString::compare(x.0, y.0))
  @list.List(a)
}

///|
/// [current_pure_db ()]
pub fn current_pure_db() -> @list.List[HintDb] {
  hints_current_db().map(x => x.1)
}

///|
/// [error_no_such_hint_database x]
fn[T] hints_error_no_such_hint_database(x : String) -> T raise {
  @lib.user_err(
    @lib.str("No such Hint database: ") + @lib.str(x) + @lib.str("."),
  )
}

// ---------------------------------------------------------------------------
// Auxiliary functions to prepare AUTOHINT objects

///|
/// [with_uid c]
fn[A] hints_with_uid(c : A) -> HintsWithUid[A] {
  { obj: c, uid: hints_uid_fresh_key(), }
}

///|
/// [secvars_of_idset env s]: if [x] is a local variable sharing a name with
/// a cleared section variable, [secvars_of_global _ (VarRef x)] should
/// return the empty set.
fn hints_secvars_of_idset(
  env : @kernel.Env,
  s : @sorted_set.SortedSet[String],
) -> @kernel.Pred[String] {
  s.fold(init=@kernel.Pred::empty(), (p, id) => {
    if @engine.is_section_variable_env(env, id) {
      p.add(id)
    } else {
      p
    }
  })
}

///|
/// [secvars_of_global env gr]
fn hints_secvars_of_global(
  env : @kernel.Env,
  gr : @kernel.GlobRef,
) -> @kernel.Pred[String] {
  hints_secvars_of_idset(env, env.vars_of_global(gr))
}

///|
/// [Constr.destRef c]
fn hints_dest_ref(c : @kernel.Constr) -> (@kernel.GlobRef, @kernel.Instance) {
  match c {
    Var(id) => (VarRef(id), @engine.EInstance::empty())
    Const(c, u) => (ConstRef(c), u)
    Ind(ind, u) => (IndRef(ind), u)
    Construct(c, u) => (ConstructRef(c), u)
    _ => abort("Constr.destRef")
  }
}

///|
/// [fresh_global_hint env sigma gr]
fn hints_fresh_global_hint(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  gr : @kernel.GlobRef,
) -> (
  (@kernel.GlobRef, @kernel.Instance),
  @kernel.Constr,
  @engine.SortContextSet?,
) raise {
  let (_, (c, ctx)) = sigma.with_supply(s => {
    @engine.fresh_global_instance(s, env, gr)
  })
  let (_, u) = hints_dest_ref(c)
  let u = @engine.EInstance::make(u)
  let ctx = if env.is_polymorphic(gr) { Some(ctx) } else { None }
  let cty = @pretyping.get_type_of(env, sigma, @engine.mk_ref_e(gr, u))
  ((gr, u), cty, ctx)
}

///|
/// [make_exact_entry env sigma info gr]
fn hints_make_exact_entry(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  info : @pretyping.HintInfo,
  gr : @kernel.GlobRef,
) -> HintsEntryT raise {
  let (c, cty, ctx) = hints_fresh_global_hint(env, sigma, gr)
  let secvars = hints_secvars_of_global(env, gr)
  let cty = @engine.strip_outer_cast(sigma, cty)
  match @engine.kind(sigma, cty) {
    Prod(_, _, _) => raise Failure("make_exact_entry")
    _ => {
      let hd = hints_head_bound(env, sigma, cty) catch {
        Bound => raise Failure("make_exact_entry")
      }
      let pri = match info.hint_priority {
        None => 0
        Some(p) => p
      }
      let pat = match info.hint_pattern {
        Some(pat) => ConstrPattern(pat.1)
        None => DefaultPattern
      }
      let h : HintsRawHint = {
        rhint_term: c,
        rhint_type: cty,
        rhint_uctx: ctx,
        rhint_arty: 0,
      }
      (
        Some(hd),
        {
          pri,
          pat: Some(pat),
          name: Some(gr),
          secvars,
          code: hints_with_uid(Give_exact(h)),
        },
      )
    }
  }
}

///|
/// [make_apply_entry env sigma hnf info gr]
fn hints_make_apply_entry(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hnf : Bool,
  info : @pretyping.HintInfo,
  gr : @kernel.GlobRef,
) -> HintsEntryT raise {
  let (c, cty, ctx) = hints_fresh_global_hint(env, sigma, gr)
  let cty = if hnf { @pretyping.hnf_constr0(env, sigma, cty) } else { cty }
  match @engine.kind(sigma, cty) {
    Prod(_, _, _) => {
      let cty = if hnf { @pretyping.nf_betaiota(env, sigma, cty) } else { cty }
      let sigma1 = hints_merge_context_set_opt(sigma, ctx)
      let ce = @proofs.mk_clenv_from(
        env,
        sigma1,
        (@engine.mk_ref_e(c.0, c.1), cty),
      )
      let c1 = @proofs.clenv_type(ce) // ~reduce:false
      let hd = hints_head_bound(env, @proofs.clenv_evd(ce), c1) catch {
        Bound => raise Failure("make_apply_entry")
      }
      let (miss, hyps) = @proofs.clenv_missing(ce)
      let nmiss = miss.length()
      let secvars = hints_secvars_of_global(env, c.0)
      let pri = match info.hint_priority {
        None => hyps + nmiss
        Some(p) => p
      }
      let pat = match info.hint_pattern {
        Some(p) => ConstrPattern(p.1)
        None => DefaultPattern
      }
      let h : HintsRawHint = {
        rhint_term: c,
        rhint_type: cty,
        rhint_uctx: ctx,
        rhint_arty: hyps,
      }
      if nmiss == 0 {
        (
          Some(hd),
          {
            pri,
            pat: Some(pat),
            name: Some(gr),
            secvars,
            code: hints_with_uid(Res_pf(h)),
          },
        )
      } else {
        (
          Some(hd),
          {
            pri,
            pat: Some(pat),
            name: Some(gr),
            secvars,
            code: hints_with_uid(ERes_pf(h)),
          },
        )
      }
    }
    _ => raise Failure("make_apply_entry")
  }
}

///|
/// [make_resolves env sigma (eapply, hnf) info ~check cr]: flags is (e,h)
/// with e=true if eapply and h=true if hnf.
fn hints_make_resolves(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags : (Bool, Bool),
  info : @pretyping.HintInfo,
  check~ : Bool,
  cr : @kernel.GlobRef,
) -> @list.List[HintsEntryT] raise {
  let (eapply, hnf) = flags
  fn try_apply(
    f : (@kernel.GlobRef) -> HintsEntryT raise,
  ) -> HintsEntryT? raise {
    let ans = f(cr) catch {
      Failure(_) => return None
      e => raise e
    }
    match ans.1.code.obj {
      ERes_pf(_) => if !eapply { None } else { Some(ans) }
      _ => Some(ans)
    }
  }

  let ents = []
  match try_apply(gr => hints_make_exact_entry(env, sigma, info, gr)) {
    Some(e) => ents.push(e)
    None => ()
  }
  match try_apply(gr => hints_make_apply_entry(env, sigma, hnf, info, gr)) {
    Some(e) => ents.push(e)
    None => ()
  }
  if check && ents.is_empty() {
    @lib.user_err(
      @printing.pr_global(cr) +
      @lib.spc() +
      (if eapply {
        @lib.str("cannot be used as a hint.")
      } else {
        @lib.str("can be used as a hint only for eauto.")
      }),
    )
  }
  @list.List(ents)
}

///|
/// [make_resolve_bundle env sigma ~check resolve_spec]
fn hints_make_resolve_bundle(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  check~ : Bool,
  resolve_spec : HintsResolveSpec,
) -> HintsResolveBundle raise {
  let resolve_entries = hints_make_resolves(
    env,
    sigma,
    (true, resolve_spec.resolve_hnf),
    resolve_spec.resolve_info,
    check~,
    resolve_spec.resolve_ref,
  )
  { resolve_spec, resolve_entries, }
}

///|
/// [discharge_preview_type gr typ]
fn hints_discharge_preview_type(
  gr : @kernel.GlobRef,
  typ : @kernel.Constr,
) -> @kernel.Constr raise {
  if @library.Global::is_in_section(gr) {
    let segment = @library.Global::section_segment_of_reference(gr)
    let cache = @kernel.create_cache(segment)
    @engine.of_constr(
      @kernel.abstract_as_type(cache, @engine.Unsafe::to_constr(typ)),
    )
  } else {
    typ
  }
}

///|
/// [resolve_spec_has_discharged_head env sigma spec]
fn hints_resolve_spec_has_discharged_head(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  spec : HintsResolveSpec,
) -> Bool raise {
  let (_, typ, ctx) = hints_fresh_global_hint(env, sigma, spec.resolve_ref)
  let typ = hints_discharge_preview_type(spec.resolve_ref, typ)
  let sigma = hints_merge_context_set_opt(sigma, ctx)
  let exact = {
    let typ = @engine.strip_outer_cast(sigma, typ)
    match @engine.kind(sigma, typ) {
      Prod(_, _, _) => false
      _ =>
        try {
          ignore(hints_head_bound(env, sigma, typ))
          true
        } catch {
          Bound => false
        }
    }
  }
  let apply = {
    let typ = if spec.resolve_hnf {
      @pretyping.hnf_constr0(env, sigma, typ)
    } else {
      typ
    }
    match @engine.kind(sigma, typ) {
      Prod(_, _, _) => {
        let typ = if spec.resolve_hnf {
          @pretyping.nf_betaiota(env, sigma, typ)
        } else {
          typ
        }
        let (_, concl) = @engine.decompose_prod_decls_e(sigma, typ)
        try {
          ignore(hints_head_bound(env, sigma, concl))
          true
        } catch {
          Bound => false
        }
      }
      _ => false
    }
  }
  exact || apply
}

///|
/// [is_eauto_only_entry]
fn hints_is_eauto_only_entry(e : HintsEntryT) -> Bool {
  match e.1.code.obj {
    ERes_pf(_) => true
    Res_pf(_)
    | Give_exact(_)
    | Res_pf_THEN_trivial_fail(_)
    | Unfold_nth(_)
    | Extern(_, _) => false
  }
}

///|
/// [Name.print]
fn hints_name_print(na : @kernel.Name) -> @lib.Pp {
  match na {
    Anonymous => @lib.str("_")
    Name(id) => @lib.str(id)
  }
}

///|
/// [report_eauto_only_entry env sigma (_, hint)]
fn hints_report_eauto_only_entry(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  e : HintsEntryT,
) -> Unit raise {
  match e.1.code.obj {
    ERes_pf({ rhint_term: c, rhint_type: cty, rhint_uctx: ctx, .. }) => {
      let sigma1 = hints_merge_context_set_opt(sigma, ctx)
      let ce = @proofs.mk_clenv_from(
        env,
        sigma1,
        (@engine.mk_ref_e(c.0, c.1), cty),
      )
      let (miss, _) = @proofs.clenv_missing(ce)
      let nmiss = miss.length()
      let variables = @lib.str(@clib.CString::plural(nmiss, "variable"))
      @lib.Feedback::msg_info(
        @lib.strbrk("The hint ") +
        @printing.pr_global(c.0) +
        @lib.strbrk(" will only be used by eauto, because applying ") +
        @printing.pr_global(c.0) +
        @lib.strbrk(" would leave ") +
        variables +
        @lib.spc() +
        @lib.prlist_with_sep(@lib.pr_comma, hints_name_print, miss) +
        @lib.strbrk(" as unresolved existential ") +
        variables +
        @lib.str("."),
      )
    }
    Res_pf(_)
    | Give_exact(_)
    | Res_pf_THEN_trivial_fail(_)
    | Unfold_nth(_)
    | Extern(_, _) => ()
  }
}

///|
/// [report_eauto_only_bundle env sigma bundle]
fn hints_report_eauto_only_bundle(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  bundle : HintsResolveBundle,
) -> Unit raise {
  if !@lib.quiet.val {
    for e in bundle.resolve_entries {
      hints_report_eauto_only_entry(env, sigma, e)
    }
  }
}

///|
/// [make_resolve_hyp env sigma hname]: used to add an hypothesis to the
/// local hint database.
fn hints_make_resolve_hyp(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hname : String,
) -> @list.List[HintsEntryT] raise {
  let e = hints_make_apply_entry(
    env,
    sigma,
    true,
    empty_hint_info(),
    VarRef(hname),
  ) catch {
    Failure(_) => return @list.List([])
    e =>
      if @lib.CErrors::noncritical(e) {
        @lib.anomaly(@lib.str("make_resolve_hyp."))
      } else {
        raise e
      }
  }
  @list.List([e])
}

///|
/// [make_unfold env eref]
fn hints_make_unfold(
  env : @kernel.Env,
  eref : @pretyping.EvaluableRef,
) -> HintsEntryT {
  let g = @pretyping.global_of_evaluable_reference(env, eref)
  (
    Some(g),
    {
      pri: 4,
      pat: None,
      name: Some(g),
      secvars: hints_secvars_of_global(env, g),
      code: hints_with_uid(Unfold_nth(eref)),
    },
  )
}

///|
/// [make_extern pri pat tacast]
fn hints_make_extern(
  pri : Int32,
  pat : @pretyping.ConstrPattern?,
  tacast : GlobGenericTactic,
) -> HintsEntryT raise {
  let hdconstr = match pat {
    None => None
    Some(c) =>
      Some(
        @pretyping.head_pattern_bound(c) catch {
          @pretyping.BoundPattern =>
            @lib.user_err(
              @lib.str(
                "Head pattern or sub-pattern must be a global constant, a section variable, an if, case, or let expression, an application, or a projection.",
              ),
            )
        },
      )
  }
  (
    hdconstr,
    {
      pri,
      pat: pat.map(p => SyntacticPattern(p)),
      name: None,
      secvars: @kernel.Pred::empty(), // Approximation
      code: hints_with_uid(Extern(pat, tacast)),
    },
  )
}

///|
/// [make_mode ref m]
fn hints_make_mode(
  ref_ : @kernel.GlobRef,
  m : @list.List[HintMode],
) -> Array[HintMode] raise {
  let (ty, _) = @kernel.type_of_global_in_context(@library.Global::env(), ref_)
  let (ctx, _) = @kernel.decompose_prod_decls(ty)
  let n = ctx.nhyps()
  let m1 = m.to_array()
  if n != m1.length() {
    @lib.user_err(
      @printing.pr_global(ref_) +
      @lib.str(" has ") +
      @lib.int(n) +
      @lib.str(" arguments while the mode declares ") +
      @lib.int(m1.length()) +
      @lib.str("."),
    )
  } else {
    m1
  }
}

///|
/// [make_trivial env sigma r]
fn hints_make_trivial(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.GlobRef,
) -> HintsEntryT raise {
  let (c, cty, ctx) = hints_fresh_global_hint(env, sigma, r)
  let sigma = hints_merge_context_set_opt(sigma, ctx)
  let t = @pretyping.hnf_constr(env, sigma, cty)
  let hd = hints_head_constr(env, sigma, t)
  let h : HintsRawHint = {
    rhint_term: c,
    rhint_type: t,
    rhint_uctx: ctx,
    rhint_arty: 0,
  }
  (
    Some(hd),
    {
      pri: 1,
      pat: Some(DefaultPattern),
      name: Some(r),
      secvars: hints_secvars_of_global(env, r),
      code: hints_with_uid(Res_pf_THEN_trivial_fail(h)),
    },
  )
}

// ---------------------------------------------------------------------------
// Declaration of the AUTOHINT library object

///|
/// [get_db dbname]: if the database does not exist, it is created.
fn hints_get_db(dbname : String) -> HintDb {
  searchtable_map(dbname) catch {
    @library.NotFound =>
      HintDb::empty(name=dbname, @kernel.transparent_state_empty, false)
  }
}

///|
/// [add_hint dbname hintlist]
fn hints_add_hint(
  dbname : String,
  hintlist : @list.List[HintsEntryT],
) -> Unit raise {
  let db = hints_get_db(dbname)
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let db1 = db.add_list(env, sigma, hintlist)
  searchtable_add((dbname, db1))
}

///|
/// [add_transparency dbname target b]
fn hints_add_transparency(
  dbname : String,
  target : HintsTransparencyTarget[@pretyping.EvaluableRef],
  b : Bool,
) -> Unit {
  let db = hints_get_db(dbname)
  let st = db.transparent_state()
  let st1 : @kernel.TransparentState = match target {
    HintsVariables =>
      {
        ..st,
        tr_var: if b {
          @kernel.Pred::full()
        } else {
          @kernel.Pred::empty()
        },
      }
    HintsConstants =>
      {
        ..st,
        tr_cst: if b {
          @kernel.Pred::full()
        } else {
          @kernel.Pred::empty()
        },
      }
    HintsProjections =>
      {
        ..st,
        tr_prj: if b {
          @kernel.Pred::full()
        } else {
          @kernel.Pred::empty()
        },
      }
    HintsReferences(grs) =>
      grs.fold(init=st, (st, gr) => {
        match gr {
          EvalConstRef(c) =>
            {
              ..st,
              tr_cst: if b {
                st.tr_cst.add(c.canonical)
              } else {
                st.tr_cst.remove(c.canonical)
              },
            }
          EvalVarRef(v) =>
            {
              ..st,
              tr_var: if b {
                st.tr_var.add(v)
              } else {
                st.tr_var.remove(v)
              },
            }
          EvalProjectionRef(p) =>
            {
              ..st,
              tr_prj: if b {
                st.tr_prj.add(p)
              } else {
                st.tr_prj.remove(p)
              },
            }
        }
      })
  }
  searchtable_add((dbname, db.set_transparent_state(st1)))
}

///|
/// [remove_hint dbname grs]
fn hints_remove_hint(
  dbname : String,
  grs : @list.List[@kernel.GlobRef],
) -> Unit {
  let env = @library.Global::env()
  let db = hints_get_db(dbname)
  let db1 = db.remove_list(env, grs)
  searchtable_add((dbname, db1))
}

///|
/// [add_cut dbname path]
fn hints_add_cut(dbname : String, path : HintsPath) -> Unit {
  let env = @library.Global::env()
  let db = hints_get_db(dbname)
  let db1 = db.add_cut(env, path)
  searchtable_add((dbname, db1))
}

///|
/// [add_mode env dbname l m]
fn hints_add_mode(
  env : @kernel.Env,
  dbname : String,
  l : @kernel.GlobRef,
  m : Array[HintMode],
) -> Unit {
  let db = hints_get_db(dbname)
  let db1 = db.add_mode(env, l, m)
  searchtable_add((dbname, db1))
}

///|
/// [db_obj]
priv struct HintsDbObj {
  db_local : Bool
  db_name : String
  db_use_dn : Bool
  db_ts : @kernel.TransparentState
}

///|
/// [warn_mismatch_create_hintdb]
let hints_warn_mismatch_create_hintdb : @lib.WarnMsg[HintsDbObj] = @lib.CWarnings::create(
  name="mismatched-hint-db",
  category=@lib.CoreCategories::automation(),
  o => {
    @lib.str("Hint Db ") +
    @lib.str(o.db_name) +
    @lib.str(" already exists and ") +
    (if o.db_use_dn { @lib.str("is not") } else { @lib.str("is") }) +
    @lib.str(" discriminated.")
  },
)

///|
/// [cache_db o]
fn hints_cache_db(o : HintsDbObj) -> Unit raise {
  let name = o.db_name
  match hints_searchtable.val.get(name) {
    None =>
      hints_searchtable_create(
        (name, HintDb::empty(name~, o.db_ts, o.db_use_dn)),
      )
    Some(db) =>
      // Explicit DBs start with full TS, implicit DBs start with empty TS
      // This should probably be controllable in Create Hint Db, otherwise
      // we have to do eg "Create HintDb foo. Hint Constants Opaque : foo."
      // and if someone else creates foo and puts some transparency hints
      // they will be overwritten.
      if db.use_dn() != o.db_use_dn {
        hints_warn_mismatch_create_hintdb.warn(o)
      }
  }
}

///|
/// [classify_db db]
fn hints_classify_db(db : HintsDbObj) -> @library.Substitutivity {
  if db.db_local {
    Dispose
  } else {
    Substitute
  }
}

///|
/// [inDB]
let hints_in_db : (HintsDbObj) -> @clib.Dyn = @library.declare_object({
  ..@library.default_object("AUTOHINT_DB"),
  cache_function: hints_cache_db,
  load_function: (_, x) => hints_cache_db(x),
  subst_function: (_, x) => x,
  classify_function: hints_classify_db,
})

///|
/// [create_hint_db local name st use_dn]: [st] is a transparency state for
/// unification using this db, [use_dn] switches the use of the
/// discrimination net for all hints and patterns.
pub fn create_hint_db(
  l : Bool,
  n : String,
  ts : @kernel.TransparentState,
  b : Bool,
) -> Unit raise {
  let hint = { db_local: l, db_name: n, db_use_dn: b, db_ts: ts, }
  @library.Lib::add_leaf(hints_in_db(hint))
}

///|
/// [hint_action]
priv enum HintsAction {
  /// [AddTransparency { grefs; state }]
  AddTransparency(HintsTransparencyTarget[@pretyping.EvaluableRef], Bool)
  AddResolveHints(@list.List[HintsResolveBundle])
  AddHints(@list.List[HintsEntryT])
  RemoveHints(@list.List[@kernel.GlobRef])
  AddCut(HintsPath)
  /// [AddMode { gref; mode }]
  AddMode(@kernel.GlobRef, Array[HintMode])
}

///|
/// [hint_obj]
priv struct HintsObj {
  hint_local : @library.Locality
  hint_name : String
  hint_action : HintsAction
}

///|
/// [discharged_hint_obj]
priv enum HintsDischargedObj {
  /// [RebuildResolveHints { discharged_local; discharged_name;
  /// discharged_bundles }]
  RebuildResolveHints(@library.Locality, String, @list.List[HintsResolveBundle])
  KeepDischargedHint(HintsObj)
}

///|
/// [is_trivial_action]
fn hints_is_trivial_action(a : HintsAction) -> Bool {
  match a {
    AddTransparency(grefs, _) =>
      match grefs {
        HintsVariables | HintsConstants | HintsProjections => false
        HintsReferences(l) => l.is_empty()
      }
    AddResolveHints(l) => l.all(b => b.resolve_entries.is_empty())
    AddHints(l) => l.is_empty()
    RemoveHints(l) => l.is_empty()
    AddCut(_) | AddMode(_, _) => false
  }
}

///|
/// [is_section_path]
fn hints_is_section_path(p : HintsPath) -> Bool {
  match p {
    PathAtom(PathAny) => false
    PathAtom(PathHints(grs)) =>
      grs.any(c => @library.is_var_ref(c) && @library.Global::is_in_section(c))
    PathStar(p) => hints_is_section_path(p)
    PathSeq(p, q) | PathOr(p, q) =>
      hints_is_section_path(p) || hints_is_section_path(q)
    PathEmpty | PathEpsilon => false
  }
}

///|
/// [superglobal h]
fn hints_superglobal(h : HintsObj) -> Bool {
  match h.hint_local {
    SuperGlobal => true
    Local | Export => false
  }
}

///|
/// [resolve_bundle_entries bundles]
fn hints_resolve_bundle_entries(
  bundles : @list.List[HintsResolveBundle],
) -> @list.List[HintsEntryT] {
  bundles.flat_map(bundle => bundle.resolve_entries)
}

///|
/// [load_autohint _ h]
fn hints_load_autohint(_i : Int32, h : HintsObj) -> Unit raise {
  let name = h.hint_name
  let superglobal = hints_superglobal(h)
  match h.hint_action {
    AddTransparency(grefs, state) =>
      if superglobal {
        hints_add_transparency(name, grefs, state)
      }
    AddResolveHints(bundles) =>
      if superglobal {
        hints_add_hint(name, hints_resolve_bundle_entries(bundles))
      }
    AddHints(hints) => if superglobal { hints_add_hint(name, hints) }
    RemoveHints(hints) => if superglobal { hints_remove_hint(name, hints) }
    AddCut(paths) => if superglobal { hints_add_cut(name, paths) }
    AddMode(gref, mode) =>
      if superglobal {
        hints_add_mode(@library.Global::env(), name, gref, mode)
      }
  }
}

///|
/// [open_autohint h]
fn hints_open_autohint(h : HintsObj) -> Unit raise {
  let superglobal = hints_superglobal(h)
  match h.hint_action {
    AddResolveHints(bundles) =>
      if !superglobal {
        hints_add_hint(h.hint_name, hints_resolve_bundle_entries(bundles))
      }
    AddHints(hints) => if !superglobal { hints_add_hint(h.hint_name, hints) }
    AddCut(paths) => if !superglobal { hints_add_cut(h.hint_name, paths) }
    AddTransparency(grefs, state) =>
      if !superglobal {
        hints_add_transparency(h.hint_name, grefs, state)
      }
    RemoveHints(hints) =>
      if !superglobal {
        hints_remove_hint(h.hint_name, hints)
      }
    AddMode(gref, mode) =>
      if !superglobal {
        hints_add_mode(@library.Global::env(), h.hint_name, gref, mode)
      }
  }
}

///|
/// [cache_autohint o]
fn hints_cache_autohint(o : HintsObj) -> Unit raise {
  hints_load_autohint(1, o)
  hints_open_autohint(o)
}

///|
/// [subst_autohint (subst, obj)], raising (see the file header).
fn hints_subst_autohint_gen(
  subst : @kernel.Substitution,
  obj : HintsObj,
) -> HintsObj raise {
  fn subst_key(gr : @kernel.GlobRef) -> @kernel.GlobRef {
    let (gr1, t) = @library.subst_global(subst, gr)
    match t {
      None => gr1
      Some(t) =>
        hints_head_bound(
          @library.Global::env(),
          @engine.EvarMap::empty(),
          @engine.of_constr(t.univ_abstracted_value),
        ) catch {
          Bound => gr1
        }
    }
  }

  fn subst_mps(c : @kernel.Constr) -> @kernel.Constr {
    @engine.of_constr(@kernel.subst_mps(subst, @engine.Unsafe::to_constr(c)))
  }

  fn subst_aux(h : HintsRawHint) -> HintsRawHint {
    let (gr, u) = h.rhint_term
    let gr1 = @library.subst_global_reference(subst, gr)
    let t1 = subst_mps(h.rhint_type)
    { ..h, rhint_term: (gr1, u), rhint_type: t1, }
  }

  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  fn subst_hint_pattern(p : HintsPattern) -> HintsPattern raise {
    match p {
      DefaultPattern => DefaultPattern
      ConstrPattern(p) =>
        ConstrPattern(@pretyping.subst_pattern(env, sigma, subst, p))
      SyntacticPattern(p) =>
        SyntacticPattern(@pretyping.subst_pattern(env, sigma, subst, p))
    }
  }

  fn subst_resolve_info(
    info : @pretyping.HintInfo,
  ) -> @pretyping.HintInfo raise {
    let hint_pattern = match info.hint_pattern {
      None => None
      Some((ids, pat)) =>
        Some((ids, @pretyping.subst_pattern(env, sigma, subst, pat)))
    }
    { ..info, hint_pattern, }
  }

  fn subst_resolve_spec(spec : HintsResolveSpec) -> HintsResolveSpec raise {
    let resolve_info = subst_resolve_info(spec.resolve_info)
    let resolve_ref = @library.subst_global_reference(subst, spec.resolve_ref)
    { ..spec, resolve_info, resolve_ref, }
  }

  fn subst_hint(hint : HintsEntryT) -> HintsEntryT raise {
    let (k, data) = hint
    let k1 = k.map(subst_key)
    let pat1 = match data.pat {
      None => None
      Some(p) => Some(subst_hint_pattern(p))
    }
    let code1 : HintAstGen[HintsRawHint] = match data.code.obj {
      Res_pf(h) => Res_pf(subst_aux(h))
      ERes_pf(h) => ERes_pf(subst_aux(h))
      Give_exact(h) => Give_exact(subst_aux(h))
      Res_pf_THEN_trivial_fail(h) => Res_pf_THEN_trivial_fail(subst_aux(h))
      Unfold_nth(ref_) =>
        Unfold_nth(@pretyping.subst_evaluable_reference(subst, ref_))
      Extern(pat, tac) => {
        let pat1 = match pat {
          None => None
          Some(p) => Some(@pretyping.subst_pattern(env, sigma, subst, p))
        }
        let tac1 = Gentactic::subst(subst, tac)
        Extern(pat1, tac1)
      }
    }
    let name1 = data.name.map(gr => @library.subst_global_reference(subst, gr))
    let uid1 = hints_uid_subst(subst, data.code.uid)
    let data1 = {
      ..data,
      pat: pat1,
      name: name1,
      code: { obj: code1, uid: uid1, },
    }
    (k1, data1)
  }

  fn subst_bundle(bundle : HintsResolveBundle) -> HintsResolveBundle raise {
    let resolve_spec = subst_resolve_spec(bundle.resolve_spec)
    let resolve_entries = bundle.resolve_entries.map(subst_hint)
    { resolve_spec, resolve_entries, }
  }

  let action = match obj.hint_action {
    AddTransparency(target, b) => {
      let target1 : HintsTransparencyTarget[@pretyping.EvaluableRef] = match
        target {
        HintsVariables => target
        HintsConstants => target
        HintsProjections => target
        HintsReferences(grs) =>
          HintsReferences(
            grs.map(r => @pretyping.subst_evaluable_reference(subst, r)),
          )
      }
      AddTransparency(target1, b)
    }
    AddResolveHints(bundles) => AddResolveHints(bundles.map(subst_bundle))
    AddHints(hints) => AddHints(hints.map(subst_hint))
    RemoveHints(grs) =>
      RemoveHints(grs.map(gr => @library.subst_global_reference(subst, gr)))
    AddCut(path) => AddCut(hints_subst_hints_path(subst, path))
    AddMode(l, m) => AddMode(@library.subst_global_reference(subst, l), m)
  }
  { ..obj, hint_action: action, }
}

///|
/// [subst_autohint (subst, obj)]
fn hints_subst_autohint(
  subst : @kernel.Substitution,
  obj : HintsObj,
) -> HintsObj {
  hints_subst_autohint_gen(subst, obj) catch {
    e =>
      abort("subst_autohint: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
}

///|
/// [is_hint_local]
fn hints_is_hint_local(l : @library.Locality) -> Bool {
  match l {
    Local => true
    Export | SuperGlobal => false
  }
}

///|
/// [classify_autohint obj]
fn hints_classify_autohint(obj : HintsObj) -> @library.Substitutivity {
  if hints_is_hint_local(obj.hint_local) ||
    hints_is_trivial_action(obj.hint_action) {
    Dispose
  } else {
    Substitute
  }
}

///|
/// [discharge_autohint obj]
fn hints_discharge_autohint(obj : HintsObj) -> HintsDischargedObj? raise {
  if hints_is_hint_local(obj.hint_local) {
    None
  } else {
    fn keep(hint_action : HintsAction) -> HintsDischargedObj? {
      if hints_is_trivial_action(hint_action) {
        None
      } else {
        Some(KeepDischargedHint({ ..obj, hint_action, }))
      }
    }

    match obj.hint_action {
      AddResolveHints(discharged_bundles) =>
        if discharged_bundles.all(b => b.resolve_entries.is_empty()) {
          None
        } else {
          Some(
            RebuildResolveHints(
              obj.hint_local,
              obj.hint_name,
              discharged_bundles,
            ),
          )
        }
      AddTransparency(grefs, state) => {
        let grefs : HintsTransparencyTarget[@pretyping.EvaluableRef] = match
          grefs {
          HintsVariables | HintsConstants | HintsProjections => grefs
          HintsReferences(grs) => {
            fn filter(e : @pretyping.EvaluableRef) -> @pretyping.EvaluableRef? {
              match e {
                EvalConstRef(_) => Some(e)
                EvalProjectionRef(p) => {
                  let p = @library.Global::discharge_proj_repr(p)
                  Some(EvalProjectionRef(p))
                }
                EvalVarRef(id) =>
                  if @library.Global::is_in_section(VarRef(id)) {
                    None
                  } else {
                    Some(e)
                  }
              }
            }

            HintsReferences(grs.filter_map(filter))
          }
        }
        keep(AddTransparency(grefs, state))
      }
      AddHints(_) | RemoveHints(_) =>
        @lib.anomaly(
          @lib.str("Unexpected non-local hint action during section discharge."),
        )
      AddCut(path) =>
        if hints_is_section_path(path) {
          None
        } else {
          keep(obj.hint_action)
        }
      AddMode(gref, mode) =>
        if @library.Global::is_in_section(gref) {
          if @library.is_var_ref(gref) {
            None
          } else {
            let inst = @library.Global::section_instance(gref)
            // Default mode for discharged parameters is output
            let mode1 = Array::make(inst.length(), ModeOutput)
            mode1.append(mode)
            keep(AddMode(gref, mode1))
          }
        } else {
          keep(obj.hint_action)
        }
    }
  }
}

///|
/// [rebuild_autohint]
fn hints_rebuild_autohint(d : HintsDischargedObj) -> HintsObj raise {
  match d {
    KeepDischargedHint(obj) => obj
    RebuildResolveHints(discharged_local, discharged_name, discharged_bundles) => {
      let env = @library.Global::env()
      let sigma = @engine.EvarMap::from_env(env)
      fn rebuild(old_bundle : HintsResolveBundle) -> HintsResolveBundle raise {
        let bundle = hints_make_resolve_bundle(
          env,
          sigma,
          check=false,
          old_bundle.resolve_spec,
        )
        if bundle.resolve_entries.is_empty() {
          @lib.user_err(
            @lib.str("The hint ") +
            @printing.pr_global(bundle.resolve_spec.resolve_ref) +
            @lib.str(" in database ") +
            @lib.quote(@lib.str(discharged_name)) +
            @lib.str(" became unusable after section discharge."),
          )
        }
        if !old_bundle.resolve_entries.any(hints_is_eauto_only_entry) &&
          bundle.resolve_entries.any(hints_is_eauto_only_entry) {
          hints_report_eauto_only_bundle(env, sigma, bundle)
        }
        bundle
      }

      let bundles = discharged_bundles.map(rebuild)
      {
        hint_local: discharged_local,
        hint_name: discharged_name,
        hint_action: AddResolveHints(bundles),
      }
    }
  }
}

///|
/// [hint_cat]
pub let hint_cat : @library.Category = @library.create_category("hints")

///|
/// [inAutoHint]
let hints_in_auto_hint : (HintsObj) -> @clib.Dyn = @library.declare_object({
  object_name: "AUTOHINT",
  object_stage: Interp,
  cache_function: hints_cache_autohint,
  load_function: hints_load_autohint,
  open_function: @library.simple_open(cat=hint_cat, hints_open_autohint),
  subst_function: hints_subst_autohint,
  classify_function: hints_classify_autohint,
  discharge_function: hints_discharge_autohint,
  rebuild_function: hints_rebuild_autohint,
})

///|
/// [check_locality locality]
fn hints_check_locality(locality : @library.Locality) -> Unit raise {
  fn not_local(what : String) -> Unit raise {
    @lib.user_err(
      @lib.str("This command does not support the ") +
      @lib.str(what) +
      @lib.str(" attribute in sections."),
    )
  }

  if @library.Lib::sections_are_opened() {
    match locality {
      Local => ()
      SuperGlobal => not_local("global")
      Export => not_local("export")
    }
  }
}

///|
/// [pr_hint_locality]
fn hints_pr_hint_locality(l : @library.Locality) -> @lib.Pp {
  match l {
    Local => @lib.str("local")
    SuperGlobal => @lib.str("global")
    Export => @lib.str("export")
  }
}

///|
/// [unsupported_section_resolve locality why]
fn hints_unsupported_section_resolve(
  locality : @library.Locality,
  why : @lib.Pp,
) -> Unit raise {
  @lib.user_err(
    @lib.str("Hint Resolve does not support the ") +
    hints_pr_hint_locality(locality) +
    @lib.str(" attribute in sections ") +
    why +
    @lib.str("."),
  )
}

///|
/// [check_resolve_locality locality entries]
fn hints_check_resolve_locality(
  locality : @library.Locality,
  entries : @list.List[(@pretyping.HintInfo, Bool, @kernel.GlobRef)],
) -> Unit raise {
  fn check(e : (@pretyping.HintInfo, Bool, @kernel.GlobRef)) -> Unit raise {
    let (info, _, gr) = e
    match locality {
      Local => ()
      SuperGlobal | Export => {
        if info.hint_pattern is Some(_) {
          hints_unsupported_section_resolve(
            locality,
            @lib.str("when an explicit pattern is provided"),
          )
        }
        match gr {
          VarRef(v) if @engine.is_section_variable_env(
              @library.Global::env(),
              v,
            ) =>
            hints_unsupported_section_resolve(
              locality,
              @lib.str("when the hint is a section variable"),
            )
          _ => ()
        }
      }
    }
  }

  if @library.Lib::sections_are_opened() {
    entries.each(check)
  }
}

///|
/// [check_resolve_spec_locality env sigma locality spec]
fn hints_check_resolve_spec_locality(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  locality : @library.Locality,
  spec : HintsResolveSpec,
) -> Unit raise {
  match locality {
    Local => ()
    SuperGlobal | Export =>
      if !hints_resolve_spec_has_discharged_head(env, sigma, spec) {
        @lib.user_err(
          @lib.str("Hint Resolve does not support the ") +
          hints_pr_hint_locality(locality) +
          @lib.str(" attribute for ") +
          @printing.pr_global(spec.resolve_ref) +
          @lib.str(
            " in this section because the hint will not have a global head ",
          ) +
          @lib.str("after section discharge."),
        )
      }
  }
}

///|
/// [make_hint ~locality name action]
fn hints_make_hint(
  locality~ : @library.Locality,
  name : String,
  action : HintsAction,
) -> HintsObj {
  { hint_local: locality, hint_name: name, hint_action: action, }
}

///|
/// [remove_hints ~locality dbnames grs]
pub fn remove_hints(
  locality~ : @library.Locality,
  dbnames : @list.List[String],
  grs : @list.List[@kernel.GlobRef],
) -> Unit raise {
  hints_check_locality(locality)
  let dbnames = if dbnames.is_empty() { @list.List(["core"]) } else { dbnames }
  for dbname in dbnames {
    let hint = hints_make_hint(locality~, dbname, RemoveHints(grs))
    @library.Lib::add_leaf(hints_in_auto_hint(hint))
  }
}

// ---------------------------------------------------------------------------
// The "Hint" vernacular command

///|
/// [add_resolves env sigma clist ~locality dbnames]
fn hints_add_resolves(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  clist : @list.List[(@pretyping.HintInfo, Bool, @kernel.GlobRef)],
  locality~ : @library.Locality,
  dbnames : @list.List[String],
) -> Unit raise {
  let specs : @list.List[HintsResolveSpec] = clist.map(x => {
    resolve_info: x.0,
    resolve_hnf: x.1,
    resolve_ref: x.2,
  })
  if @library.Lib::sections_are_opened() {
    for spec in specs {
      hints_check_resolve_spec_locality(env, sigma, locality, spec)
    }
  }
  for dbname in dbnames {
    let bundles = specs.map(spec => {
      hints_make_resolve_bundle(env, sigma, check=true, spec)
    })
    for b in bundles {
      hints_report_eauto_only_bundle(env, sigma, b)
    }
    let hint = hints_make_hint(locality~, dbname, AddResolveHints(bundles))
    @library.Lib::add_leaf(hints_in_auto_hint(hint))
  }
}

///|
/// [add_unfolds env l ~locality dbnames]
fn hints_add_unfolds(
  env : @kernel.Env,
  l : @list.List[@pretyping.EvaluableRef],
  locality~ : @library.Locality,
  dbnames : @list.List[String],
) -> Unit raise {
  for dbname in dbnames {
    let hint = hints_make_hint(
      locality~,
      dbname,
      AddHints(l.map(u => hints_make_unfold(env, u))),
    )
    @library.Lib::add_leaf(hints_in_auto_hint(hint))
  }
}

///|
/// [add_cuts l ~locality dbnames]
fn hints_add_cuts(
  l : HintsPath,
  locality~ : @library.Locality,
  dbnames : @list.List[String],
) -> Unit raise {
  for dbname in dbnames {
    let hint = hints_make_hint(locality~, dbname, AddCut(l))
    @library.Lib::add_leaf(hints_in_auto_hint(hint))
  }
}

///|
/// [add_mode l m ~locality dbnames]
fn hints_add_mode_cmd(
  l : @kernel.GlobRef,
  m : @list.List[HintMode],
  locality~ : @library.Locality,
  dbnames : @list.List[String],
) -> Unit raise {
  for dbname in dbnames {
    let m1 = hints_make_mode(l, m)
    let hint = hints_make_hint(locality~, dbname, AddMode(l, m1))
    @library.Lib::add_leaf(hints_in_auto_hint(hint))
  }
}

///|
/// [add_transparency l b ~locality dbnames]
fn hints_add_transparency_cmd(
  l : HintsTransparencyTarget[@pretyping.EvaluableRef],
  b : Bool,
  locality~ : @library.Locality,
  dbnames : @list.List[String],
) -> Unit raise {
  for dbname in dbnames {
    let hint = hints_make_hint(locality~, dbname, AddTransparency(l, b))
    @library.Lib::add_leaf(hints_in_auto_hint(hint))
  }
}

///|
/// [add_extern info tacast ~locality dbname]
fn hints_add_extern(
  info : @pretyping.HintInfo,
  tacast : GlobGenericTactic,
  locality~ : @library.Locality,
  dbname : String,
) -> Unit raise {
  let pat = match info.hint_pattern {
    None => None
    Some((_, pat)) => Some(pat)
  }
  let hint = hints_make_hint(
    locality~,
    dbname,
    AddHints(
      @list.List([hints_make_extern(info.hint_priority.unwrap(), pat, tacast)]),
    ),
  )
  @library.Lib::add_leaf(hints_in_auto_hint(hint))
}

///|
/// [add_externs info tacast ~locality dbnames]
fn hints_add_externs(
  info : @pretyping.HintInfo,
  tacast : GlobGenericTactic,
  locality~ : @library.Locality,
  dbnames : @list.List[String],
) -> Unit raise {
  for dbname in dbnames {
    hints_add_extern(info, tacast, locality~, dbname)
  }
}

///|
/// [add_trivials env sigma l ~locality dbnames]
fn hints_add_trivials(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@kernel.GlobRef],
  locality~ : @library.Locality,
  dbnames : @list.List[String],
) -> Unit raise {
  for dbname in dbnames {
    let l = l.map(c => hints_make_trivial(env, sigma, c))
    let hint = hints_make_hint(locality~, dbname, AddHints(l))
    @library.Lib::add_leaf(hints_in_auto_hint(hint))
  }
}

///|
/// [hints_entry]; [hnf] is a [Bool].
pub(all) enum HintsEntry {
  HintsResolveEntry(@list.List[(@pretyping.HintInfo, Bool, @kernel.GlobRef)])
  HintsImmediateEntry(@list.List[@kernel.GlobRef])
  HintsCutEntry(HintsPath)
  HintsUnfoldEntry(@list.List[@pretyping.EvaluableRef])
  HintsTransparencyEntry(HintsTransparencyTarget[@pretyping.EvaluableRef], Bool)
  HintsModeEntry(@kernel.GlobRef, @list.List[HintMode])
  HintsExternEntry(@pretyping.HintInfo, GlobGenericTactic)
}

///|
/// [warn_non_local_section_hint]
let hints_warn_non_local_section_hint : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="non-local-section-hint",
  category=@lib.CoreCategories::automation(),
  _ => {
    @lib.strbrk(
      "This hint is not local but depends on a section variable. It will disappear when the section is closed.",
    )
  },
)

///|
/// [is_notlocal]
fn hints_is_notlocal(l : @library.Locality) -> Bool {
  match l {
    Local => false
    Export | SuperGlobal => true
  }
}

///|
/// [add_hints ~locality dbnames h]
pub fn add_hints(
  locality~ : @library.Locality,
  dbnames : @list.List[String],
  h : HintsEntry,
) -> Unit raise {
  match h {
    HintsResolveEntry(entries) =>
      hints_check_resolve_locality(locality, entries)
    HintsImmediateEntry(_) | HintsUnfoldEntry(_) | HintsExternEntry(_, _) =>
      hints_check_locality(locality)
    HintsTransparencyEntry(
      HintsVariables
      | HintsConstants
      | HintsProjections,
      _,
    ) => ()
    HintsTransparencyEntry(HintsReferences(grs), _) =>
      for gr in grs {
        let gr = @pretyping.global_of_evaluable_reference(
          @library.Global::env(),
          gr,
        )
        if hints_is_notlocal(locality) &&
          @library.is_var_ref(gr) &&
          @library.Global::is_in_section(gr) {
          hints_warn_non_local_section_hint.warn(())
        }
      }
    HintsCutEntry(p) =>
      if hints_is_notlocal(locality) && hints_is_section_path(p) {
        hints_warn_non_local_section_hint.warn(())
      }
    HintsModeEntry(gr, _) =>
      if hints_is_notlocal(locality) &&
        @library.is_var_ref(gr) &&
        @library.Global::is_in_section(gr) {
        hints_warn_non_local_section_hint.warn(())
      }
  }
  if dbnames.contains("nocore") {
    @lib.user_err(
      @lib.str("The hint database \"nocore\" is meant to stay empty."),
    )
  }
  if dbnames.is_empty() {
    abort("assert false")
  }
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  match h {
    HintsResolveEntry(lhints) =>
      hints_add_resolves(env, sigma, lhints, locality~, dbnames)
    HintsImmediateEntry(lhints) =>
      hints_add_trivials(env, sigma, lhints, locality~, dbnames)
    HintsCutEntry(lhints) => hints_add_cuts(lhints, locality~, dbnames)
    HintsModeEntry(l, m) => hints_add_mode_cmd(l, m, locality~, dbnames)
    HintsUnfoldEntry(lhints) =>
      hints_add_unfolds(env, lhints, locality~, dbnames)
    HintsTransparencyEntry(lhints, b) =>
      hints_add_transparency_cmd(lhints, b, locality~, dbnames)
    HintsExternEntry(info, tacexp) =>
      hints_add_externs(info, tacexp, locality~, dbnames)
  }
}

///|
/// [expand_constructor_hints env sigma lems]
fn hints_expand_constructor_hints(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  lems : @list.List[@kernel.GlobRef],
) -> @list.List[@kernel.GlobRef] {
  lems.flat_map(lem => {
    match lem {
      IndRef(ind) => {
        let n = @pretyping.nconstructors(env, ind)
        let res : Array[@kernel.GlobRef] = []
        for i in 0..<n {
          res.push(ConstructRef({ ind, idx: i + 1, }))
        }
        @list.List(res)
      }
      ConstRef(cst) => @list.List([ConstRef(cst)])
      VarRef(id) => @list.List([VarRef(id)])
      ConstructRef(cstr) => @list.List([ConstructRef(cstr)])
    }
  })
}

///|
/// [constructor_hints env sigma eapply lems]
fn hints_constructor_hints(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  eapply : Bool,
  lems : @list.List[@kernel.GlobRef],
) -> @list.List[HintsEntryT] raise {
  let lems = hints_expand_constructor_hints(env, sigma, lems)
  lems.flat_map(lem => {
    hints_make_resolves(
      env,
      sigma,
      (eapply, true),
      empty_hint_info(),
      check=true,
      lem,
    )
  })
}

///|
/// [make_local_hint_db env sigma ?ts eapply lems]: create a Hint database
/// from the pairs (name, constr). Useful to take the current goal
/// hypotheses as hints; Boolean tells if lemmas with evars are allowed.
pub fn make_local_hint_db(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ts? : @kernel.TransparentState,
  eapply : Bool,
  lems : @list.List[@kernel.GlobRef],
) -> HintDb raise {
  let sign = @engine.named_context(env)
  let ts = match ts {
    None => searchtable_map("core").transparent_state()
    Some(ts) => ts
  }
  let hintlist = sign.flat_map(decl => {
    hints_make_resolve_hyp(env, sigma, decl.id())
  })
  HintDb::empty(ts, false)
  .add_list(env, sigma, hintlist)
  .add_list(env, sigma, hints_constructor_hints(env, sigma, eapply, lems))
}

///|
/// [make_db_list dbnames]
pub fn make_db_list(dbnames : @list.List[String]) -> @list.List[HintDb] raise {
  let mut has_core = false
  let mut has_nocore = false
  for db in dbnames {
    if db == "core" {
      has_core = true
    } else if db == "nocore" {
      has_nocore = true
    }
  }
  let dbnames = match (has_core, has_nocore) {
    (true, true) =>
      @lib.user_err(
        @lib.str("The core and nocore databases are mutually exclusive"),
      )
    (true, false) => dbnames
    (false, true) => dbnames.filter(x => x != "nocore")
    (false, false) => dbnames.prepend("core")
  }
  dbnames.map(db => {
    searchtable_map(db) catch {
      @library.NotFound => hints_error_no_such_hint_database(db)
    }
  })
}

///|
/// [push_resolves env sigma hint db]
pub fn push_resolves(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hint : @kernel.GlobRef,
  db : HintDb,
) -> HintDb raise {
  let entries = hints_make_resolves(
    env,
    sigma,
    (true, false),
    empty_hint_info(),
    check=false,
    hint,
  )
  db.add_list(env, sigma, entries)
}

///|
/// [push_resolve_hyp env sigma hname db]: used to add an hypothesis to the
/// local hint database; never raises a user exception; if the hyp cannot be
/// used as a Hint, it is not added.
pub fn push_resolve_hyp(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  decl : String,
  db : HintDb,
) -> HintDb raise {
  let entries = hints_make_resolve_hyp(env, sigma, decl)
  db.add_list(env, sigma, entries)
}
