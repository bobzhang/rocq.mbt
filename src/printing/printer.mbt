// Port of printing/printer.ml, first part: printers of terms, types,
// patterns, sorts, global references and universe contexts. The printers of
// contexts, evars, assumptions and goals are in printer_context.mbt.
//
// Deviations:
// * Optional arguments with a default computed at call time
//   ([?(flags=current_combined())]) are [flags? : T] options resolved
//   inside the function, so that callers can forward them as OCaml does
//   with [?flags].
// * The printers raise the errors of externalisation (and of the
//   [Nametab]), as the OCaml functions propagate exceptions.
// * [Termops.Internal.set_print_constr] takes a non-raising printer in the
//   MoonBit engine: the registered printer is [pr_leconstr_env]; when it
//   raises, the raw printer [Termops.Internal.debug_print_constr] is used
//   instead (OCaml propagates the exception to the caller of the hook).
// * [Not_found] of [Nametab.pr_global_env] / [Termops.pr_global_env] is
//   [@library.NotFound]; [Environ.lookup_mind] on an unknown inductive in
//   [id_of_global] raises [@library.NotFound] too (it is caught, as
//   [Not_found] is, by [safe_extern_wrapper]).
// * [constr_under_binders] is [(List[String], Constr)].
// * The universe printers of the OCaml kernel ([UVars.Instance.pr],
//   [PConstraints.pr], ...) are ported in univ_printers.mbt.

///|
fn init_printer() -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Printing", "Fully", "Qualified"],
    optread: @library.Nametab::print_fully_qualified,
    optwrite: b => @library.Nametab::set_print_fully_qualified(b),
  }) catch {
    e =>
      abort(
        "Printer: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
  @engine.Internal::set_print_constr((env, sigma, t) => pr_leconstr_env(
    flags=current_combined(),
    env,
    sigma,
    t,
  ) catch {
    _ => @engine.Internal::debug_print_constr(sigma, t)
  })
}

///|
fn current_combined() -> @pretyping.PrintingFlags {
  @pretyping.PrintingFlags::current()
}

///|
fn current_extern() -> @pretyping.ExternFlags {
  @pretyping.ExternFlags::current()
}

///|
fn combined_or_current(
  flags : @pretyping.PrintingFlags?,
) -> @pretyping.PrintingFlags {
  match flags {
    Some(f) => f
    None => current_combined()
  }
}

///|
fn extern_or_current(
  flags : @pretyping.ExternFlags?,
) -> @pretyping.ExternFlags {
  match flags {
    Some(f) => f
    None => current_extern()
  }
}

// Terms -----------------------------------------------------------------

// [goal_concl_style] means that all names of goal/section variables and
// all names of rel variables (if any) in the given env and all short names
// of global definitions of the current module must be avoided while
// printing bound variables. Otherwise, short names of global definitions
// are printed qualified and only names of goal/section variables and rel
// names that do _not_ occur in the scope of the binder to be printed are
// avoided.

// When a [Printing Reversible] flag is set, the externalization is checked
// for reparsability and the printing flags are possibly made more explicit
// accordingly, hence rendering uses the flags returned by
// [checked_extern].

///|
fn checked_extern_constr(
  inctx? : Bool,
  scope? : String,
  flags~ : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@pretyping.PrintingFlags, @interp.ConstrExpr) raise {
  checked_extern(
    flags~,
    extern_=flags => @interp.extern_constr(
      flags~,
      env,
      sigma,
      t,
      inctx?,
      scope?,
    ),
    kind=RTerm,
    env,
    sigma,
    t,
  )
}

///|
fn checked_extern_type(
  goal_concl_style? : Bool,
  impargs? : @list.List[@pretyping.BindingKind],
  flags~ : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@pretyping.PrintingFlags, @interp.ConstrExpr) raise {
  checked_extern(
    flags~,
    extern_=flags => @interp.extern_type(
      flags~,
      env,
      sigma,
      t,
      goal_concl_style?,
      impargs?,
    ),
    kind=RType,
    env,
    sigma,
    t,
  )
}

///|
pub fn pr_econstr_n_env(
  inctx? : Bool,
  scope? : String,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : @interp.EntryRelativeLevel,
  t : @kernel.Constr,
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let (flags, c) = checked_extern_constr(
    inctx?,
    scope?,
    flags~,
    env,
    sigma,
    t,
  )
  let ppflags = of_printing_flags(flags)
  pr_constr_expr_n(flags=ppflags, env, sigma, n, c)
}

///|
pub fn pr_econstr_env(
  inctx? : Bool,
  scope? : String,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let (flags, c) = checked_extern_constr(
    inctx?,
    scope?,
    flags~,
    env,
    sigma,
    t,
  )
  let ppflags = of_printing_flags(flags)
  pr_constr_expr(flags=ppflags, env, sigma, c)
}

///|
pub fn pr_leconstr_env(
  inctx? : Bool,
  scope? : String,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let (flags, c) = checked_extern_constr(
    inctx?,
    scope?,
    flags~,
    env,
    sigma,
    t,
  )
  let ppflags = of_printing_flags(flags)
  pr_lconstr_expr(flags=ppflags, env, sigma, c)
}

///|
/// [pr_constr_n_env]: on a kernel term ([EConstr.of_constr] is the
/// identity).
pub fn pr_constr_n_env(
  inctx? : Bool,
  scope? : String,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : @interp.EntryRelativeLevel,
  c : @kernel.Constr,
) -> @lib.Pp raise {
  pr_econstr_n_env(inctx?, scope?, flags?, env, sigma, n, c)
}

///|
pub fn pr_constr_env(
  inctx? : Bool,
  scope? : String,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp raise {
  pr_econstr_env(inctx?, scope?, flags?, env, sigma, c)
}

///|
pub fn pr_lconstr_env(
  inctx? : Bool,
  scope? : String,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp raise {
  pr_leconstr_env(inctx?, scope?, flags?, env, sigma, c)
}

///|
/// [pr_constr_under_binders_env_gen]. Warning: clashes can occur with
/// variables of same name in env but we also need to preserve the actual
/// names of the patterns.
fn pr_constr_under_binders_env_gen(
  pr : (@pretyping.PrintingFlags?, @kernel.Env, @engine.EvarMap, @kernel.Constr) -> @lib.Pp raise,
  flags : @pretyping.PrintingFlags?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  under : (@list.List[String], @kernel.Constr),
) -> @lib.Pp raise {
  let (ids, c) = under
  let assums = ids.map(id => (
    ({ name: Name(id), relevance: Relevant } : @kernel.BinderAnnot),
    // dummy
    @kernel.mk_prop,
  ))
  pr(flags, @engine.push_rels_assum(assums, env), sigma, c)
}

///|
pub fn pr_constr_under_binders_env(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  under : (@list.List[String], @kernel.Constr),
) -> @lib.Pp raise {
  pr_constr_under_binders_env_gen(
    (flags, env, sigma, c) => pr_econstr_env(flags?, env, sigma, c),
    flags,
    env,
    sigma,
    under,
  )
}

///|
pub fn pr_lconstr_under_binders_env(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  under : (@list.List[String], @kernel.Constr),
) -> @lib.Pp raise {
  pr_constr_under_binders_env_gen(
    (flags, env, sigma, c) => pr_leconstr_env(flags?, env, sigma, c),
    flags,
    env,
    sigma,
    under,
  )
}

///|
pub fn pr_etype_env(
  goal_concl_style? : Bool,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let (flags, c) = checked_extern_type(
    goal_concl_style?,
    flags~,
    env,
    sigma,
    t,
  )
  let ppflags = of_printing_flags(flags)
  pr_constr_expr(flags=ppflags, env, sigma, c)
}

///|
pub fn pr_letype_env(
  goal_concl_style? : Bool,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  impargs? : @list.List[@pretyping.BindingKind],
  t : @kernel.Constr,
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let (flags, c) = checked_extern_type(
    goal_concl_style?,
    impargs?,
    flags~,
    env,
    sigma,
    t,
  )
  let ppflags = of_printing_flags(flags)
  pr_lconstr_expr(flags=ppflags, env, sigma, c)
}

///|
pub fn pr_type_env(
  goal_concl_style? : Bool,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp raise {
  pr_etype_env(goal_concl_style?, flags?, env, sigma, c)
}

///|
pub fn pr_ltype_env(
  goal_concl_style? : Bool,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  impargs? : @list.List[@pretyping.BindingKind],
  c : @kernel.Constr,
) -> @lib.Pp raise {
  pr_letype_env(goal_concl_style?, flags?, env, sigma, impargs?, c)
}

///|
/// [pr_ljudge_env]: the components of the pair are computed right to left,
/// as OCaml evaluates tuples.
pub fn pr_ljudge_env(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
) -> (@lib.Pp, @lib.Pp) raise {
  let ty = pr_leconstr_env(flags?, env, sigma, j.uj_type)
  let va = pr_leconstr_env(flags?, env, sigma, j.uj_val)
  (va, ty)
}

///|
pub fn pr_lglob_constr_env(
  flags? : @pretyping.ExternFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @lib.DAst[@pretyping.GlobConstrR],
) -> @lib.Pp raise {
  let flags = extern_or_current(flags)
  let ppflags = of_extern_flags(flags)
  pr_lconstr_expr(
    flags=ppflags,
    env,
    sigma,
    @interp.extern_glob_constr(@interp.extern_env(flags~, env, sigma), c),
  )
}

///|
pub fn pr_glob_constr_env(
  flags? : @pretyping.ExternFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @lib.DAst[@pretyping.GlobConstrR],
) -> @lib.Pp raise {
  let flags = extern_or_current(flags)
  let ppflags = of_extern_flags(flags)
  pr_constr_expr(
    flags=ppflags,
    env,
    sigma,
    @interp.extern_glob_constr(@interp.extern_env(flags~, env, sigma), c),
  )
}

///|
pub fn pr_closed_glob_n_env(
  goal_concl_style? : Bool,
  inctx? : Bool,
  scope? : String,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : @interp.EntryRelativeLevel,
  c : @pretyping.ClosedGlobConstr,
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let ppflags = of_printing_flags(flags)
  pr_constr_expr_n(
    flags=ppflags,
    env,
    sigma,
    n,
    @interp.extern_closed_glob(
      goal_concl_style?,
      inctx?,
      scope?,
      flags~,
      env,
      sigma,
      c,
    ),
  )
}

///|
pub fn pr_closed_glob_env(
  goal_concl_style? : Bool,
  inctx? : Bool,
  scope? : String,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @pretyping.ClosedGlobConstr,
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let ppflags = of_printing_flags(flags)
  pr_constr_expr(
    flags=ppflags,
    env,
    sigma,
    @interp.extern_closed_glob(
      goal_concl_style?,
      inctx?,
      scope?,
      flags~,
      env,
      sigma,
      c,
    ),
  )
}

///|
pub fn pr_closed_lglob_env(
  goal_concl_style? : Bool,
  inctx? : Bool,
  scope? : String,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @pretyping.ClosedGlobConstr,
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let ppflags = of_printing_flags(flags)
  pr_lconstr_expr(
    flags=ppflags,
    env,
    sigma,
    @interp.extern_closed_glob(
      goal_concl_style?,
      inctx?,
      scope?,
      flags~,
      env,
      sigma,
      c,
    ),
  )
}

///|
pub fn pr_lconstr_pattern_env(
  flags? : @pretyping.ExternFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @pretyping.ConstrPatternR[@pretyping.Empty],
) -> @lib.Pp raise {
  let flags = extern_or_current(flags)
  let ppflags = of_extern_flags(flags)
  pr_lconstr_pattern_expr(
    flags=ppflags,
    env,
    sigma,
    @interp.extern_constr_pattern(
      flags~,
      @engine.names_of_rel_context(env),
      sigma,
      c,
    ),
  )
}

///|
pub fn pr_constr_pattern_env(
  flags? : @pretyping.ExternFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @pretyping.ConstrPatternR[@pretyping.Empty],
) -> @lib.Pp raise {
  let flags = extern_or_current(flags)
  let ppflags = of_extern_flags(flags)
  pr_constr_pattern_expr(
    flags=ppflags,
    env,
    sigma,
    @interp.extern_constr_pattern(
      flags~,
      @engine.names_of_rel_context(env),
      sigma,
      c,
    ),
  )
}

///|
pub fn pr_uninstantiated_lconstr_pattern_env(
  flags? : @pretyping.ExternFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @pretyping.ConstrPatternR[@pretyping.GenConstrGlb],
) -> @lib.Pp raise {
  let flags = extern_or_current(flags)
  let ppflags = of_extern_flags(flags)
  pr_lconstr_pattern_expr(
    flags=ppflags,
    env,
    sigma,
    @interp.extern_uninstantiated_pattern(
      flags~,
      @engine.names_of_rel_context(env),
      sigma,
      c,
    ),
  )
}

///|
pub fn pr_uninstantiated_constr_pattern_env(
  flags? : @pretyping.ExternFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @pretyping.ConstrPatternR[@pretyping.GenConstrGlb],
) -> @lib.Pp raise {
  let flags = extern_or_current(flags)
  let ppflags = of_extern_flags(flags)
  pr_constr_pattern_expr(
    flags=ppflags,
    env,
    sigma,
    @interp.extern_uninstantiated_pattern(
      flags~,
      @engine.names_of_rel_context(env),
      sigma,
      c,
    ),
  )
}

///|
pub fn pr_cases_pattern(
  flags? : @pretyping.ExternFlags,
  t : @lib.DAst[@pretyping.CasesPatternR],
) -> @lib.Pp raise {
  let flags = extern_or_current(flags)
  let ppflags = of_extern_flags(flags)
  pr_cases_pattern_expr(
    flags=ppflags,
    @interp.extern_cases_pattern(flags~, @sorted_set.SortedSet::empty(), t),
  )
}

///|
pub fn pr_sort(
  universes? : Bool,
  qualities? : Bool,
  sigma : @engine.EvarMap,
  s : @kernel.Sort,
) -> @lib.Pp {
  let flags = @pretyping.DetypeFlags::current()
  let universes = match universes {
    Some(b) => b
    None => flags.universes
  }
  let qualities = match qualities {
    Some(b) => b
    None => flags.qualities
  }
  pr_sort_expr(@interp.extern_sort(universes~, qualities~, sigma, s))
}

///|
pub fn pr_in_comment(x : @lib.Pp) -> @lib.Pp {
  @lib.str("(* ") + x + @lib.str(" *)")
}

// Term printers resilient to [Nametab] errors ----------------------------

// When the nametab isn't up-to-date, the term printers above could raise
// [Not_found] during [Nametab.shortest_qualid_of_global]. In this case, we
// build here a fully-qualified name based upon the kernel modpath and label
// of constants, and the idents in the [mutual_inductive_body] for the
// inductives and constructors (needs an environment for this).

///|
fn lookup_mind_or_not_found(
  env : @kernel.Env,
  kn : @kernel.MutInd,
) -> @kernel.MutualInductiveBody raise @library.NotFound {
  match env.lookup_mind_opt(kn) {
    Some(mib) => mib
    None => raise @library.NotFound
  }
}

///|
pub fn id_of_global(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> String raise @library.NotFound {
  match r {
    ConstRef(kn) => kn.label
    IndRef({ mind: kn, idx: 0 }) => kn.label
    IndRef({ mind: kn, idx: i }) =>
      lookup_mind_or_not_found(env, kn).mind_packets[i].mind_typename
    ConstructRef({ ind: { mind: kn, idx: i }, idx: j }) =>
      lookup_mind_or_not_found(env, kn).mind_packets[i].mind_consnames[j - 1]
    VarRef(v) => v
  }
}

///|
pub fn dirpath_of_mp(mp : @kernel.ModPath) -> @kernel.DirPath {
  match mp {
    MPfile(sl) => sl
    MPbound(uid) => { ids: [uid.id] }
    MPdot(mp, l) => @library.add_dirpath_suffix(dirpath_of_mp(mp), l)
  }
}

///|
fn dirpath_of_global(r : @kernel.GlobRef) -> @kernel.DirPath {
  match r {
    ConstRef(kn) => dirpath_of_mp(kn.modpath)
    IndRef({ mind: kn, .. }) | ConstructRef({ ind: { mind: kn, .. }, .. }) =>
      dirpath_of_mp(kn.modpath)
    VarRef(_) => @kernel.DirPath::empty()
  }
}

///|
pub fn qualid_of_global(
  loc? : @lib.Loc,
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> @library.Qualid raise @library.NotFound {
  // OCaml evaluates the arguments of [make_qualid] right to left.
  let id = id_of_global(env, r)
  @library.make_qualid(loc?, dirpath_of_global(r), id)
}

///|
pub fn[A] safe_extern_wrapper(
  f : (@kernel.Env, @engine.EvarMap, A) -> @lib.Pp raise,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : A,
) -> @lib.Pp? raise {
  let orig_extern_ref = @interp.get_extern_reference()
  // OCaml: [try orig_extern_ref vars r with ...]: [?loc] only goes to the
  // fallback.
  let extern_ref = (loc : @lib.Loc?, vars, r) => orig_extern_ref(None, vars, r) catch {
    e =>
      if @lib.CErrors::noncritical(e) {
        qualid_of_global(loc?, env, r)
      } else {
        raise e
      }
  }
  @interp.set_extern_reference(extern_ref)
  let p = f(env, sigma, c) catch {
    e =>
      if @lib.CErrors::noncritical(e) {
        @interp.set_extern_reference(orig_extern_ref)
        return None
      } else {
        raise e
      }
  }
  @interp.set_extern_reference(orig_extern_ref)
  Some(p)
}

///|
pub fn[A] safe_gen(
  f : (@kernel.Env, @engine.EvarMap, A) -> @lib.Pp raise,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : A,
) -> @lib.Pp raise {
  match safe_extern_wrapper(f, env, sigma, c) {
    None => @lib.str("??")
    Some(v) => v
  }
}

///|
pub fn safe_pr_lconstr_env(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp raise {
  safe_gen((env, sigma, c) => pr_lconstr_env(flags?, env, sigma, c), env, sigma, c)
}

///|
pub fn safe_pr_constr_env(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp raise {
  safe_gen((env, sigma, c) => pr_constr_env(flags?, env, sigma, c), env, sigma, c)
}

///|
fn int_max(a : Int, b : Int) -> Int {
  if a >= b {
    a
  } else {
    b
  }
}

///|
let q_ident : String = "α"

///|
let u_ident : String = "u"

///|
fn add_id(
  bounds : @sorted_set.SortedSet[String],
  na : @kernel.Name,
) -> @sorted_set.SortedSet[String] {
  match na {
    Anonymous => bounds
    Name(id) => bounds.insert(id)
  }
}

///|
/// [Array.fold_left2_map freshen_name bounds user_names names]
fn freshen_names(
  bounds : @sorted_set.SortedSet[String],
  user_names : Array[@kernel.Name],
  names : Array[@kernel.Name],
) -> (@sorted_set.SortedSet[String], Array[@kernel.Name]) {
  if user_names.length() != names.length() {
    abort("Invalid_argument: Array.fold_left2_map")
  }
  let mut bounds = bounds
  let res = []
  for i in 0..<names.length() {
    match (user_names[i], names[i]) {
      (Name(id), _) => res.push(@kernel.Name::Name(id))
      (Anonymous, Anonymous) => res.push(@kernel.Name::Anonymous)
      (Anonymous, Name(id)) => {
        let b = bounds
        let id = @engine.next_ident_away_from(id, id => b.contains(id))
        bounds = bounds.insert(id)
        res.push(@kernel.Name::Name(id))
      }
    }
  }
  (bounds, res)
}

///|
/// [Array.fold_left_map gen_name (uid, bounds) names]
fn gen_names(
  uid : String,
  bounds : @sorted_set.SortedSet[String],
  names : Array[@kernel.Name],
) -> Array[@kernel.Name] {
  let mut uid = uid
  let mut bounds = bounds
  let res = []
  for na in names {
    match na {
      Name(id) => res.push(@kernel.Name::Name(id))
      Anonymous => {
        let b = bounds
        uid = @engine.next_ident_away_from(uid, id => b.contains(id))
        bounds = bounds.insert(uid)
        res.push(@kernel.Name::Name(uid))
      }
    }
  }
  res
}

///|
/// [fill_names ?user_names uctx]: replace the names in [uctx] with either
/// the exact names in [user_names]; the existing names in [uctx],
/// eventually freshened; or fresh names generated from the default id.
pub fn fill_names(
  user_names? : (@kernel.GlobRef, @engine.UnivNameList),
  uctx : @kernel.AbstractContext,
) -> @kernel.AbstractContext raise @engine.UniverseLengthMismatch {
  let { quals, univs } = uctx.names
  let (user_qnames, user_unames) = match user_names {
    None =>
      (
        quals.map(_ => @kernel.Name::Anonymous),
        univs.map(_ => @kernel.Name::Anonymous),
      )
    Some((gref, { qualities, ext_ql, univlevels, ext_ul })) => {
      let quals = qualities.map(lname => lname.v)
      let univs = univlevels.map(lname => lname.v)
      let context_size = uctx.size()
      let quals = if ext_ql {
        let n = int_max(context_size.0 - quals.length(), 0)
        quals + Array::make(n, @kernel.Name::Anonymous)
      } else {
        quals
      }
      let univs = if ext_ul {
        let n = int_max(context_size.1 - univs.length(), 0)
        univs + Array::make(n, @kernel.Name::Anonymous)
      } else {
        univs
      }
      let user_size = (quals.length(), univs.length())
      if context_size != user_size {
        raise @engine.UniverseLengthMismatch(None, {
          gref,
          actual: uctx.size(),
          expect: (quals.length(), univs.length()),
        })
      } else {
        (quals, univs)
      }
    }
  }
  let boundqs = user_qnames.fold(init=@sorted_set.SortedSet::empty(), add_id)
  let boundus = user_unames.fold(init=@sorted_set.SortedSet::empty(), add_id)
  let (boundqs, quals) = freshen_names(boundqs, user_qnames, quals)
  let (boundus, univs) = freshen_names(boundus, user_unames, univs)
  let quals = gen_names(q_ident, boundqs, quals)
  let univs = gen_names(u_ident, boundus, univs)
  uctx.refine_names({ quals, univs })
}

///|
pub fn pr_sort_context_set(
  sigma : @engine.EvarMap,
  c : @engine.SortContextSet,
) -> @lib.Pp {
  if @pretyping.print_universes.val && !c.is_empty() {
    let ctx = pr_sort_context(sigma.sort_printer(), c)
    @lib.fnl() + pr_in_comment(@lib.v(0, ctx))
  } else {
    @lib.mt()
  }
}

///|
pub fn pr_universe_ctx(
  sigma : @engine.EvarMap,
  variance? : Array[@kernel.Variance],
  c : @kernel.UContext,
) -> @lib.Pp {
  if @pretyping.print_universes.val && !c.is_empty() {
    @lib.fnl() +
    pr_in_comment(@lib.v(0, pr_ucontext(sigma.sort_printer(), variance?, c)))
  } else {
    @lib.mt()
  }
}

///|
pub fn pr_abstract_universe_ctx(
  sigma : @engine.EvarMap,
  variance? : Array[@kernel.Variance],
  private_? : @kernel.ContextSet,
  c : @kernel.AbstractContext,
) -> @lib.Pp {
  let priv_ = match private_ {
    Some(p) => p
    None =>
      {
        levels: @sorted_set.SortedSet::empty(),
        constraints: @sorted_set.SortedSet::empty(),
      }
  }
  let has_priv = !priv_.is_empty()
  if @pretyping.print_universes.val && (!c.is_empty() || has_priv) {
    let prlev = u => @engine.pr_evd_level(sigma, u)
    let ppub = (if has_priv {
        @lib.str("Public universes:") + @lib.fnl()
      } else {
        @lib.mt()
      }) +
      @lib.v(0, pr_abstract_context(sigma.sort_printer(), variance?, c))
    let ppriv = if has_priv {
      @lib.fnl() +
      @lib.str("Private universes:") +
      @lib.fnl() +
      @lib.v(0, pr_context_set(prlev, priv_))
    } else {
      @lib.mt()
    }
    @lib.fnl() + pr_in_comment(ppub + ppriv)
  } else {
    @lib.mt()
  }
}

///|
pub fn pr_universes(
  sigma : @engine.EvarMap,
  variance? : Array[@kernel.Variance],
  private_? : @kernel.ContextSet,
  u : @kernel.Universes,
) -> @lib.Pp {
  match u {
    Monomorphic => @lib.mt()
    Polymorphic(ctx) => pr_abstract_universe_ctx(sigma, variance?, private_?, ctx)
  }
}

// Global references -------------------------------------------------------

///|
pub fn pr_global_env(
  vars : @sorted_set.SortedSet[String],
  r : @kernel.GlobRef,
) -> @lib.Pp raise @library.NotFound {
  @library.Nametab::pr_global_env(vars, r)
}

///|
pub fn pr_global(r : @kernel.GlobRef) -> @lib.Pp raise @library.NotFound {
  pr_global_env(@sorted_set.SortedSet::empty(), r)
}

///|
pub fn pr_abstract_universe_binder(
  evd : @engine.EvarMap,
  auctx : @kernel.AbstractContext,
) -> @lib.Pp {
  let printer = evd.sort_printer()
  let uctx = auctx.repr()
  let pp = if uctx.is_empty() {
    @lib.mt()
  } else if uctx.constraints.is_empty() {
    @lib.h(pr_instance(printer, uctx.instance))
  } else {
    @lib.h(pr_instance(printer, uctx.instance) + @lib.str(" | ")) +
    @lib.h(@lib.v(0, pr_pconstraints(printer, uctx.constraints)))
  }
  @lib.str("@{") + pp + @lib.str("}")
}

///|
pub fn pr_universe_instance(
  evd : @engine.EvarMap,
  inst : @kernel.Instance,
) -> @lib.Pp {
  @lib.str("@{") + pr_instance(evd.sort_printer(), inst) + @lib.str("}")
}

///|
pub fn[A] pr_puniverses(
  f : (@kernel.Env, A) -> @lib.Pp raise,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cu : (A, @kernel.Instance),
) -> @lib.Pp raise {
  let (c, u) = cu
  if @pretyping.print_universes.val {
    let pu = pr_universe_instance(sigma, u)
    f(env, c) + pu
  } else {
    f(env, c)
  }
}

///|
pub fn pr_existential_key(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  evk : Int,
) -> @lib.Pp raise {
  @engine.pr_existential_key(env, sigma, evk)
}

///|
pub fn pr_existential(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ev : (Int, @clib.SList[@kernel.Constr]),
) -> @lib.Pp raise {
  pr_lconstr_env(flags?, env, sigma, @engine.mk_evar(ev))
}

///|
pub fn pr_constant(
  env : @kernel.Env,
  cst : @kernel.Constant,
) -> @lib.Pp raise @library.NotFound {
  @engine.pr_global_env(env, ConstRef(cst))
}

///|
pub fn pr_inductive(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> @lib.Pp raise @library.NotFound {
  @engine.pr_global_env(env, IndRef(ind))
}

///|
pub fn pr_constructor(
  env : @kernel.Env,
  cstr : @kernel.Constructor,
) -> @lib.Pp raise @library.NotFound {
  @engine.pr_global_env(env, ConstructRef(cstr))
}

///|
pub fn pr_pconstant(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : (@kernel.Constant, @kernel.Instance),
) -> @lib.Pp raise {
  pr_puniverses((env, c) => pr_constant(env, c), env, sigma, c)
}

///|
pub fn pr_pinductive(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : (@kernel.Inductive, @kernel.Instance),
) -> @lib.Pp raise {
  pr_puniverses((env, c) => pr_inductive(env, c), env, sigma, c)
}

///|
pub fn pr_pconstructor(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : (@kernel.Constructor, @kernel.Instance),
) -> @lib.Pp raise {
  pr_puniverses((env, c) => pr_constructor(env, c), env, sigma, c)
}

///|
pub fn pr_evaluable_reference(
  env : @kernel.Env,
  r : @pretyping.EvaluableRef,
) -> @lib.Pp raise @library.NotFound {
  pr_global(@pretyping.global_of_evaluable_reference(env, r))
}

///|
pub fn pr_notation_interpretation_env(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @lib.DAst[@pretyping.GlobConstrR],
) -> @lib.Pp raise {
  let flags = { ..@pretyping.ExternFlags::current(), notations: false }
  pr_glob_constr_env(flags~, env, sigma, c)
}
