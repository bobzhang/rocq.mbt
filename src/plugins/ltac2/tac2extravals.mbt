// Port of plugins/ltac2/tac2extravals.ml: the parsing, intern and interp
// functions of various builtin expressions (constr quotations, syntactic
// classes, etc.).
//
// Deviations:
// * The module-level effects are [init_tac2extravals_1] (the ML objects of
//   the quotations, the interpretation of Ltac2 in terms, the printers and
//   the notation substitution: the consecutive [let () = ...] blocks up to
//   [Gentactic.register_print]), [init_tac2extravals_2] (the syntax classes
//   [keyword] to [thunk]) and [init_tac2extravals_3] (the syntax classes
//   after [warn_unqualified_delimiters], a registering top-level [let]).
//   The private helpers of each block are [t2extravals_*].
// * [Tac2quote.Refs.x] is [refs_x]; Tac2quote's functions are named as in
//   the header of tac2quote.mbt ([quote_of_list], [quote_thunk], ...).
// * [Tac2syn.SyntaxRule (s, f)] is [syntax_rule(s, f)]; destructuring
//   [interp_syntax_class c] gives the erased [rule_syntax] / [rule_act]
//   (tac2syn.mbt). [TacSyn.x] is [Syntax::x].
// * The existential [seqrule = SeqRule : 'a TacSyn.seq * ('a -> raw_tacexpr
//   list)] needs polymorphic recursion, which MoonBit's monomorphization
//   rejects: it is [T2extravalsSeqRule] on the erased sequence
//   ([SyntaxSeq::erase], the values of [snoc] being [SVPair]s).
// * [exception NotFoundHypVar] is the private suberror
//   [T2extravalsNotFoundHypVar]; [Id.Map.find] on a missing variable raises
//   [@library.NotFound] (OCaml's [Not_found]); the [assert]s abort.
// * [Id.Set.fold] / [Id.Set.elements] (observable: order of the
//   let-bindings, first error, printing) use [@kernel.id_set_elements]
//   (OCaml's order).
// * [Libnames.qualid_of_string] of the constants [delimiters_qid],
//   [level_qid], [custom_qid] is computed when used (it cannot fail).

///|
fn[A] t2extravals_return(x : A) -> @engine.Tactic[A] {
  @engine.tcl_unit(x)
}

// ML types ------------------------------------------------------------------

///|
/// Embed all Ltac2 data into Values
fn t2extravals_to_lvar(ist : Environment) -> @pretyping.LtacVarMap {
  let lfun = set_env(ist, @sorted_map.SortedMap::empty())
  { ..@pretyping.empty_lvar, ltac_genargs: lfun, }
}

///|
fn t2extravals_gtypref(kn : @kernel.KerName) -> GlbTypexpr[Int32] {
  GTypRef(Other(kn), @list.List([]))
}

///|
fn t2extravals_of_glob_constr(
  c : @pretyping.GlobConstr,
) -> OrGlbTacexpr[@pretyping.GlobConstr] {
  match c.get() {
    GGenarg(g) =>
      match g.prj(wit_ltac2_var_quotation) {
        Some(v) =>
          match v.0 {
            ConstrVar => GlbTacexpr(GTacVar(v.1))
            _ => GlbVal(c)
          }
        None => GlbVal(c)
      }
    _ => GlbVal(c)
  }
}

///|
fn t2extravals_intern_constr(
  ist : @interp.GlobSign,
  c : @interp.ConstrExpr,
) -> @pretyping.GlobConstr raise {
  let scope : @pretyping.TypingConstraint = WithoutTypeConstraint
  let c2 = @interp.intern_core(scope, ist, c)
  c2
}

///|
fn t2extravals_intern_constr_tacexpr(
  ist : @interp.GlobSign,
  c : @interp.ConstrExpr,
) -> (OrGlbTacexpr[@pretyping.GlobConstr], GlbTypexpr[Int32]) raise {
  let c = t2extravals_intern_constr(ist, c)
  let v = t2extravals_of_glob_constr(c)
  (v, t2extravals_gtypref(refs_t_constr))
}

///|
fn t2extravals_interp_constr(
  flags : @pretyping.InferenceFlags,
  ist : Environment,
  c : @pretyping.GlobConstr,
) -> @engine.Tactic[Valexpr] {
  let ist = t2extravals_to_lvar(ist)
  pf_apply(catch_exceptions=true, (env, sigma) => {
    let (sigma, c) = @pretyping.understand_ltac(
      flags,
      env,
      sigma,
      ist,
      WithoutTypeConstraint,
      c,
    )
    let c = of_constr(c)
    @engine.tcl_bind(@engine.PvUnsafe::tcl_evars(sigma), _ => {
      @engine.tcl_unit(c)
    })
  })
}

///|
fn t2extravals_define_constr() -> Unit {
  let intern = t2extravals_intern_constr_tacexpr
  let interp = (ist, c) => t2extravals_interp_constr(constr_flags, ist, c)
  let print = (env, sigma, c) => {
    @lib.str("constr:(") +
    @printing.pr_lglob_constr_env(env, sigma, c) +
    @lib.str(")")
  }
  let raw_print = (env, sigma, c) => {
    @lib.str("constr:(") +
    @printing.pr_lconstr_expr(flags=@printing.current_flags(), env, sigma, c) +
    @lib.str(")")
  }
  let subst = (subst, c) => {
    @pretyping.subst_glob_constr(@library.Global::env(), subst, c)
  }
  let obj : MlObject[@interp.ConstrExpr, @pretyping.GlobConstr] = {
    ml_intern: (ist, c) => intern(ist, c),
    ml_subst: (s, c) => subst(s, c),
    ml_interp: (ist, c) => interp(ist, c),
    ml_print: (env, sigma, c) => print(env, sigma, c),
    ml_raw_print: (env, sigma, c) => raw_print(env, sigma, c),
  }
  define_ml_object(wit_constr, obj)
}

///|
fn t2extravals_define_open_constr() -> Unit {
  let intern = t2extravals_intern_constr_tacexpr
  let interp = (ist, c) => {
    t2extravals_interp_constr(open_constr_no_classes_flags, ist, c)
  }
  let print = (env, sigma, c) => {
    @lib.str("open_constr:(") +
    @printing.pr_lglob_constr_env(env, sigma, c) +
    @lib.str(")")
  }
  let raw_print = (env, sigma, c) => {
    @lib.str("open_constr:(") +
    @printing.pr_lconstr_expr(flags=@printing.current_flags(), env, sigma, c) +
    @lib.str(")")
  }
  let subst = (subst, c) => {
    @pretyping.subst_glob_constr(@library.Global::env(), subst, c)
  }
  let obj : MlObject[@interp.ConstrExpr, @pretyping.GlobConstr] = {
    ml_intern: (ist, c) => intern(ist, c),
    ml_subst: (s, c) => subst(s, c),
    ml_interp: (ist, c) => interp(ist, c),
    ml_print: (env, sigma, c) => print(env, sigma, c),
    ml_raw_print: (env, sigma, c) => raw_print(env, sigma, c),
  }
  define_ml_object(wit_open_constr, obj)
}

///|
fn t2extravals_define_ident() -> Unit {
  let interp = (_ : Environment, id : String) => {
    t2extravals_return(of_ident(id))
  }
  let print = (_ : @kernel.Env, _ : @engine.EvarMap, id : String) => {
    @lib.str("ident:(") + @lib.str(id) + @lib.str(")")
  }
  let obj : MlObject[String, String] = {
    ml_intern: (_, id) => (GlbVal(id), t2extravals_gtypref(refs_t_ident)),
    ml_interp: (ist, c) => interp(ist, c),
    ml_subst: (_, id) => id,
    ml_print: (env, sigma, c) => print(env, sigma, c),
    ml_raw_print: (env, sigma, c) => print(env, sigma, c),
  }
  define_ml_object(quote_wit_ident, obj)
}

///|
fn t2extravals_define_pattern() -> Unit {
  let intern = (ist : @interp.GlobSign, c : @interp.ConstrExpr) => {
    let env = ist.genv
    let sigma = @engine.EvarMap::from_env(env)
    let ltacvars : @interp.LtacSign = {
      ltac_vars: ist.ltacvars,
      ltac_bound: @sorted_set.SortedSet::empty(),
      ltac_extra: ist.extra,
    }
    let (_, pat) = @interp.intern_constr_pattern(
      env,
      sigma,
      c,
      strict_check=ist.strict_check,
      as_type=false,
      ltacvars~,
    )
    (GlbVal(pat), t2extravals_gtypref(refs_t_pattern))
  }
  let subst = (subst, c) => {
    let env = @library.Global::env()
    let sigma = @engine.EvarMap::from_env(env)
    @pretyping.subst_uninstantiated_pattern(env, sigma, subst, c)
  }
  let print = (env, sigma, pat) => {
    @lib.str("pat:(") +
    @printing.pr_uninstantiated_lconstr_pattern_env(env, sigma, pat) +
    @lib.str(")")
  }
  let raw_print = (env, sigma, pat) => {
    @lib.str("pat:(") +
    @printing.pr_lconstr_pattern_expr(
      flags=@printing.current_flags(),
      env,
      sigma,
      pat,
    ) +
    @lib.str(")")
  }
  let interp = (env : Environment, c : @pretyping.UninstantiatedPattern) => {
    let ist = t2extravals_to_lvar(env)
    pf_apply(catch_exceptions=true, (env, sigma) => {
      let c = @pretyping.interp_pattern(env, sigma, ist, c)
      t2extravals_return(of_pattern(c))
    })
  }
  let obj : MlObject[@interp.ConstrExpr, @pretyping.UninstantiatedPattern] = {
    ml_intern: (ist, c) => intern(ist, c),
    ml_interp: (ist, c) => interp(ist, c),
    ml_subst: (s, c) => subst(s, c),
    ml_print: (env, sigma, c) => print(env, sigma, c),
    ml_raw_print: (env, sigma, c) => raw_print(env, sigma, c),
  }
  define_ml_object(wit_pattern, obj)
}

///|
fn t2extravals_define_preterm() -> Unit {
  let intern = (ist : @interp.GlobSign, c : @interp.ConstrExpr) => {
    let c = t2extravals_intern_constr(ist, c)
    (
      GlbVal((@sorted_set.SortedSet::empty(), c)),
      t2extravals_gtypref(refs_t_preterm),
    )
  }
  let interp = (
    env : Environment,
    p : (@sorted_set.SortedSet[String], @pretyping.GlobConstr),
  ) => {
    let (ids, c) = p
    let get_preterm = (id : String) => {
      match env.env_ist.get(id) {
        Some(v) => to_preterm(v)
        None => abort("Tac2extravals: assertion failed (unbound preterm)")
      }
    }
    let untyped = ids.fold(init=@sorted_map.SortedMap::empty(), (m, id) => {
      m.insert(id, get_preterm(id))
    })
    let closure : @pretyping.Closure = {
      idents: @sorted_map.SortedMap::empty(),
      typed: @sorted_map.SortedMap::empty(),
      untyped,
      genargs: set_env(env, @sorted_map.SortedMap::empty()),
    }
    let c : @pretyping.ClosedGlobConstr = { closure, term: c, }
    t2extravals_return(of_preterm(c))
  }
  let subst = (
    subst : @kernel.Substitution,
    p : (@sorted_set.SortedSet[String], @pretyping.GlobConstr),
  ) => {
    let (ids, c) = p
    (ids, @pretyping.subst_glob_constr(@library.Global::env(), subst, c))
  }
  let print = (
    env : @kernel.Env,
    sigma : @engine.EvarMap,
    p : (@sorted_set.SortedSet[String], @pretyping.GlobConstr),
  ) => {
    let (ids, c) = p
    let ppids = if ids.is_empty() {
      @lib.mt()
    } else {
      @lib.prlist_with_sep(
        @lib.spc,
        @lib.str,
        @list.List(@kernel.id_set_elements(ids)),
      ) +
      @lib.spc() +
      @lib.str("|-") +
      @lib.spc()
    }
    @lib.hov(
      2,
      @lib.str("preterm:(") +
      ppids +
      @printing.pr_lglob_constr_env(env, sigma, c) +
      @lib.str(")"),
    )
  }
  let raw_print = (env, sigma, c) => {
    @lib.str("preterm:(") +
    @printing.pr_lconstr_expr(flags=@printing.current_flags(), env, sigma, c) +
    @lib.str(")")
  }
  let obj : MlObject[
    @interp.ConstrExpr,
    (@sorted_set.SortedSet[String], @pretyping.GlobConstr),
  ] = {
    ml_intern: (ist, c) => intern(ist, c),
    ml_interp: (ist, c) => interp(ist, c),
    ml_subst: (s, c) => subst(s, c),
    ml_print: (env, sigma, c) => print(env, sigma, c),
    ml_raw_print: (env, sigma, c) => raw_print(env, sigma, c),
  }
  define_ml_object(wit_preterm, obj)
}

///|
fn t2extravals_define_reference() -> Unit {
  let intern = (_ : @interp.GlobSign, ref_ : QReference) => {
    match ref_.v {
      QHypothesis(id) =>
        (
          GlbVal(@kernel.GlobRef::VarRef(id)),
          t2extravals_gtypref(refs_t_reference),
        )
      QReference(qid) => {
        let gr = @interp.locate_global_with_alias(qid) catch {
          e if @lib.Loc::strip(e) is @library.NotFound =>
            @library.Nametab::error_global_not_found(qid)
          e => raise e
        }
        (GlbVal(gr), t2extravals_gtypref(refs_t_reference))
      }
    }
  }
  let subst = (s, c) => @library.subst_global_reference(s, c)
  let interp = (_ : Environment, gr : @kernel.GlobRef) => {
    t2extravals_return(of_reference(gr))
  }
  let print = (_ : @kernel.Env, _ : @engine.EvarMap, r : @kernel.GlobRef) => {
    match r {
      VarRef(id) =>
        @lib.str("reference:(") + @lib.str("&") + @lib.str(id) + @lib.str(")")
      r => @lib.str("reference:(") + @printing.pr_global(r) + @lib.str(")")
    }
  }
  let raw_print = (_ : @kernel.Env, _ : @engine.EvarMap, r : QReference) => {
    match r.v {
      QReference(qid) =>
        @lib.str("reference:(") + @library.pr_qualid(qid) + @lib.str(")")
      QHypothesis(id) => @lib.str("reference:(&") + @lib.str(id) + @lib.str(")")
    }
  }
  let obj : MlObject[QReference, @kernel.GlobRef] = {
    ml_intern: (ist, c) => intern(ist, c),
    ml_subst: (s, c) => subst(s, c),
    ml_interp: (ist, c) => interp(ist, c),
    ml_print: (env, sigma, c) => print(env, sigma, c),
    ml_raw_print: (env, sigma, c) => raw_print(env, sigma, c),
  }
  define_ml_object(quote_wit_reference, obj)
}

///|
fn t2extravals_define_module() -> Unit {
  let intern = (_ : @interp.GlobSign, qid : @library.Qualid) => {
    let m = @library.Nametab::locate_module(qid) catch {
      e if @lib.Loc::strip(e) is @library.NotFound =>
        @library.Nametab::locate_modtype(qid) catch {
          e if @lib.Loc::strip(e) is @library.NotFound => {
            let d = @library.openmods.locate(qid) catch {
              e if @lib.Loc::strip(e) is @library.NotFound =>
                @lib.CErrors::user_err(
                  loc?=qid.loc,
                  @lib.str("Unknown module ") +
                  @library.pr_qualid(qid) +
                  @lib.str("."),
                )
              e => raise e
            }
            match d {
              DirOpenModule(m) | DirOpenModtype(m) => m
              DirOpenSection(_) =>
                @lib.CErrors::user_err(
                  loc?=qid.loc,
                  @library.pr_qualid(qid) +
                  @lib.str(" is a section, expected a module."),
                )
            }
          }
          e => raise e
        }
      e => raise e
    }
    (GlbVal(m), t2extravals_gtypref(refs_t_module))
  }
  let subst = (s, c) => @kernel.subst_mp(s, c)
  let interp = (_ : Environment, m : @kernel.ModPath) => {
    t2extravals_return(of_modpath(m))
  }
  // XXX nametab based print? share code with tac2core if so
  let print = (_ : @kernel.Env, _ : @engine.EvarMap, m : @kernel.ModPath) => {
    @lib.str("module:(") + m.print() + @lib.str(")")
  }
  let raw_print = (_ : @kernel.Env, _ : @engine.EvarMap, r : @library.Qualid) => {
    @lib.str("module:(") + @library.pr_qualid(r) + @lib.str(")")
  }
  let obj : MlObject[@library.Qualid, @kernel.ModPath] = {
    ml_intern: (ist, c) => intern(ist, c),
    ml_subst: (s, c) => subst(s, c),
    ml_interp: (ist, c) => interp(ist, c),
    ml_print: (env, sigma, c) => print(env, sigma, c),
    ml_raw_print: (env, sigma, c) => raw_print(env, sigma, c),
  }
  define_ml_object(wit_module, obj)
}

// Ltac2 in terms ------------------------------------------------------------

///|
fn t2extravals_register_ltac2_constr_interp() -> Unit {
  let interp = (
    loc : @lib.Loc?,
    poly : @engine.PolyFlags,
    env : @pretyping.GlobEnv,
    sigma : @engine.EvarMap,
    tycon : @kernel.Constr?,
    p : (@sorted_set.SortedSet[String], GlbTacexpr),
  ) => {
    let (ids, tac) = p
    // Syntax prevents bound notation variables in constr quotations
    let ist = get_env(env.lfun())
    if !ids.iter().all(id => ist.env_ist.contains(id)) {
      abort("Tac2extravals: assertion failed (unbound notation variable)")
    }
    let tac = @engine.tcl_ignore(interp(ist, tac))
    let name = "ltac2"
    let (sigma, concl) = match tycon {
      Some(ty) => (sigma, ty)
      None => env.new_type_evar(sigma, src=(loc, InternalHole))
    }
    let inline = @tactics.get_inline_abstract_subproof()
    let (c, sigma) = @proofs.refine_by_tactic(
      inline~,
      name~,
      poly~,
      env.renamed_env(),
      sigma,
      concl,
      tac,
    )
    let j : @kernel.Judgment = { uj_val: c, uj_type: concl, }
    (j, sigma)
  }
  @pretyping.register_constr_interp0(wit_ltac2_constr, interp)
}

///|
fn t2extravals_check_judge(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tycon : @kernel.Constr?,
  j : @kernel.Judgment,
) -> (@kernel.Judgment, @engine.EvarMap) raise {
  match tycon {
    None => (j, sigma)
    Some(ty) => {
      let sigma = @pretyping.unify_leq_delay(env, sigma, j.uj_type, ty) catch {
        e =>
          match @lib.Loc::strip(e) {
            @pretyping.UnableToUnify(sigma, e) =>
              @pretyping.error_actual_type(loc?, env, sigma, j, ty, e)
            _ => raise e
          }
      }
      ({ ..j, uj_type: ty, }, sigma)
    }
  }
}

///|
fn t2extravals_find_var(ist : Environment, id : String) -> Valexpr raise {
  match ist.env_ist.get(id) {
    Some(v) => v
    None => raise @library.NotFound
  }
}

///|
fn t2extravals_interp_constr_var_as_constr(
  loc? : @lib.Loc,
  env : @pretyping.GlobEnv,
  sigma : @engine.EvarMap,
  tycon : @kernel.Constr?,
  id : String,
) -> (@kernel.Judgment, @engine.EvarMap) raise {
  let ist = get_env(env.lfun())
  let env = env.renamed_env()
  let c = t2extravals_find_var(ist, id)
  let c = to_constr(c)
  let t = @pretyping.get_type_of(env, sigma, c)
  let j : @kernel.Judgment = { uj_val: c, uj_type: t, }
  t2extravals_check_judge(loc?, env, sigma, tycon, j)
}

///|
fn t2extravals_interp_preterm_var_as_constr(
  loc? : @lib.Loc,
  env : @pretyping.GlobEnv,
  sigma : @engine.EvarMap,
  tycon : @kernel.Constr?,
  id : String,
) -> (@kernel.Judgment, @engine.EvarMap) raise {
  ignore(loc)
  let ist = get_env(env.lfun())
  let env = env.renamed_env()
  let c = t2extravals_find_var(ist, id)
  let { closure, term, } = to_preterm(c)
  let vars : @pretyping.LtacVarMap = {
    ltac_constrs: closure.typed,
    ltac_uconstrs: closure.untyped,
    ltac_idents: closure.idents,
    ltac_genargs: closure.genargs,
  }
  let flags = preterm_flags
  let tycon : @pretyping.TypingConstraint = match tycon {
    Some(ty) => OfType(ty)
    None => WithoutTypeConstraint
  }
  let (sigma, t, ty) = @pretyping.understand_ltac_ty(
    flags, env, sigma, vars, tycon, term,
  )
  (@kernel.make_judge(t, ty), sigma)
}

///|
/// [exception NotFoundHypVar of Id.t * Id.t]
priv suberror T2extravalsNotFoundHypVar {
  NotFoundHypVar(String, String)
}

///|
fn t2extravals_register_not_found_hyp_var_handler() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      NotFoundHypVar(id0, id) =>
        Some(
          @lib.str("Hypothesis ") +
          @lib.quote(@lib.str(id)) +
          @lib.str(" (value of ltac2 variable ") +
          @lib.quote(@lib.str(id0)) +
          @lib.str(") not found."),
        )
      _ => None
    }
  })
}

///|
fn t2extravals_interp_hyp_var_as_constr(
  loc? : @lib.Loc,
  globenv : @pretyping.GlobEnv,
  sigma : @engine.EvarMap,
  tycon : @kernel.Constr?,
  id0 : String,
) -> (@kernel.Judgment, @engine.EvarMap) raise {
  let ist = get_env(globenv.lfun())
  let env = globenv.renamed_env()
  let v = t2extravals_find_var(ist, id0)
  let id = to_ident(v)
  let c = globenv.lookup_renamed(id) catch {
    e if @lib.Loc::strip(e) is @library.NotFound =>
      @lib.Loc::raise_with_loc(NotFoundHypVar(id0, id), loc?)
    e => raise e
  }
  let j = @pretyping.get_judgment_of(env, sigma, c)
  t2extravals_check_judge(loc?, env, sigma, tycon, j)
}

///|
fn t2extravals_register_var_quotation_interp() -> Unit {
  let interp = (
    loc : @lib.Loc?,
    _poly : @engine.PolyFlags,
    env : @pretyping.GlobEnv,
    sigma : @engine.EvarMap,
    tycon : @kernel.Constr?,
    p : (VarQuotationKind, String),
  ) => {
    let (kind, id) = p
    match kind {
      ConstrVar =>
        t2extravals_interp_constr_var_as_constr(loc?, env, sigma, tycon, id)
      PretermVar =>
        t2extravals_interp_preterm_var_as_constr(loc?, env, sigma, tycon, id)
      HypVar =>
        t2extravals_interp_hyp_var_as_constr(loc?, env, sigma, tycon, id)
      PatternVar => abort("Tac2extravals: assertion failed (pattern variable)")
    }
  }
  @pretyping.register_constr_interp0(wit_ltac2_var_quotation, interp)
}

///|
fn t2extravals_register_ltac2_tac_interp() -> Unit {
  let interp = (
    _ist : @sorted_map.SortedMap[String, @pretyping.Val],
    tac : GlbTacexpr,
  ) => {
    // XXX should we be doing something with the ist?
    let tac = interp(empty_environment, tac)
    @engine.tcl_ignore(tac)
  }
  @tactics.Gentactic::register_interp(wit_ltac2_tac, interp)
}

///|
fn t2extravals_register_var_quotation_interp_pat() -> Unit {
  let interp = (
    _env : @kernel.Env,
    _sigma : @engine.EvarMap,
    ist : @pretyping.LtacVarMap,
    p : (VarQuotationKind, String),
  ) => {
    let (kind, id) = p
    match kind {
      ConstrVar => abort("Tac2extravals: assertion failed") // checked at intern time
      PretermVar => abort("Tac2extravals: assertion failed")
      HypVar => abort("Tac2extravals: assertion failed")
      PatternVar => ()
    }
    let ist = get_env(ist.ltac_genargs)
    let c = t2extravals_find_var(ist, id)
    let c = to_pattern(c)
    c
  }
  @pretyping.register_interp_pat(wit_ltac2_var_quotation, interp)
}

///|
fn t2extravals_register_var_quotation_print() -> Unit {
  let pr_raw = (p : (@vernac.Lident?, @vernac.Lident)) => {
    let (kind, id) = p
    @printing.PrinterBasic((_env, _sigma) => {
      let ppkind = match kind {
        None => @lib.mt()
        Some(kind) => @lib.str(kind.v) + @lib.str(":")
      }
      @lib.str("$") + ppkind + @lib.str(id.v)
    })
  }
  let pr_glb = (p : (VarQuotationKind, String)) => {
    let (kind, id) = p
    @printing.PrinterBasic((_env, _sigma) => {
      let ppkind = match kind {
        ConstrVar => @lib.mt()
        PretermVar => @lib.str("preterm:")
        PatternVar => @lib.str("pattern:")
        HypVar => @lib.str("hyp:")
      }
      @lib.str("$") + ppkind + @lib.str(id)
    })
  }
  @printing.register_constr_print(wit_ltac2_var_quotation, x => pr_raw(x), x => {
    pr_glb(x)
  })
}

///|
fn t2extravals_register_ltac2_constr_ntn_subst() -> Unit {
  let subs = (
    ntnvars : @sorted_map.SortedMap[String, @interp.NtnvarStatus],
    globs : (String) -> @pretyping.GlobConstr? raise,
    orig : (@sorted_set.SortedSet[String], GlbTacexpr),
  ) => {
    let (ids, tac) = orig
    if ids.is_empty() {
      // closed tactic
      orig
    } else {
      // Let-bind the notation terms inside the tactic
      let used_ntnvars = Ref(@sorted_set.SortedSet::empty())
      let bnd = Ref(@list.List([]))
      for id in @kernel.id_set_elements(ids) {
        let (used, c) = @interp.with_used_ntnvars(ntnvars, () => globs(id))
        match c {
          None =>
            @lib.CErrors::user_err(
              @lib.str("Notation variable ") +
              @lib.str(id) +
              @lib.str(" cannot be used in ltac2."),
            )
          Some(c) => {
            let c = GTacExt(wit_preterm.inj_glb((used, c)))
            used_ntnvars.val = used_ntnvars.val.union(used)
            bnd.val = bnd.val.prepend((@kernel.Name::Name(id), c))
          }
        }
      }
      let used = used_ntnvars.val
      let bnd = bnd.val
      let tac = if bnd.is_empty() { tac } else { GTacLet(false, bnd, tac) }
      (used, tac)
    }
  }
  @interp.register_ntn_subst0(wit_ltac2_constr, subs)
}

///|
fn t2extravals_register_ltac2_constr_print() -> Unit {
  let pr_raw = (e : RawTacexpr) => {
    @printing.PrinterBasic((_env, _sigma) => {
      let avoid = @sorted_set.SortedSet::empty()
      // FIXME avoid set, same as pr_glb
      pr_rawexpr_gen(avoid~, E5, e)
    })
  }
  let pr_glb = (p : (@sorted_set.SortedSet[String], GlbTacexpr)) => {
    let (ids, e) = p
    let ids = {
      let ids = @list.List(@kernel.id_set_elements(ids))
      if ids.is_empty() {
        @lib.mt()
      } else {
        @lib.hov(0, @lib.pr_sequence(@lib.str, ids) + @lib.str(" |-")) +
        @lib.spc()
      }
    }
    // FIXME avoid set
    // eg "Ltac2 bla foo := constr:(ltac2:(foo X.foo))"
    // gets incorrectly printed as "fun foo => constr:(ltac2:(foo foo))"
    // NB: can't pass through evar map store as the evar map we get is a
    // dummy, see Ppconstr.pr_genarg
    @printing.PrinterBasic((_env, _sigma) => {
      ids + pr_glbexpr(avoid=@sorted_set.SortedSet::empty(), e)
    })
  }
  @printing.register_constr_print(wit_ltac2_constr, x => pr_raw(x), x => {
    pr_glb(x)
  })
}

///|
fn t2extravals_register_ltac2_tac_print() -> Unit {
  let pr_raw = (e : RawTacexpr) => {
    @printing.PrinterBasic((_, _) => {
      pr_rawexpr_gen(avoid=@sorted_set.SortedSet::empty(), E5, e)
    })
  }
  let pr_glb = (e : GlbTacexpr) => {
    @printing.PrinterBasic((_, _) => {
      pr_glbexpr(avoid=@sorted_set.SortedSet::empty(), e)
    })
  }
  @tactics.Gentactic::register_print(wit_ltac2_tac, x => pr_raw(x), x => {
    pr_glb(x)
  })
}

///|
/// The consecutive module-level blocks of the ML objects, the
/// interpretation of Ltac2 in terms and the printers, in source order.
fn init_tac2extravals_1() -> Unit {
  t2extravals_define_constr()
  t2extravals_define_open_constr()
  t2extravals_define_ident()
  t2extravals_define_pattern()
  t2extravals_define_preterm()
  t2extravals_define_reference()
  t2extravals_define_module()
  t2extravals_register_ltac2_constr_interp()
  t2extravals_register_not_found_hyp_var_handler()
  t2extravals_register_var_quotation_interp()
  t2extravals_register_ltac2_tac_interp()
  t2extravals_register_var_quotation_interp_pat()
  t2extravals_register_var_quotation_print()
  t2extravals_register_ltac2_constr_ntn_subst()
  t2extravals_register_ltac2_constr_print()
  t2extravals_register_ltac2_tac_print()
}
