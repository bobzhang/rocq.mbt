// Port of vernac/himsg.ml (first part: contraction of contexts, printers,
// kernel type errors): the error explainers. himsg_part2.mbt has the
// pretyping, unification and evar errors; himsg_part3.mbt the module,
// typeclass, refiner, inductive, primitive, scheme, pattern-matching and
// notation errors; himsg_part4.mbt the registration of the handlers.
//
// Public API (the names of himsg.mli, plus the per-kind explainers the
// other vernac modules use): [explain_type_error], [explain_pretype_error],
// [explain_refiner_error], [explain_not_guarded], [explain_inductive_error],
// [explain_module_error], [explain_module_internalization_error],
// [explain_typeclass_error], [explain_recursion_scheme_error],
// [explain_pattern_matching_error]. Private helpers carry the prefix
// [himsg_].
//
// Deviations:
// * Terms: [EConstr.t] and [Constr.t] are the same type here, so the
//   [EConstr.of_constr] conversions and [of_type_error] are identities. The
//   kernel type errors are specialised to kernel terms (see PORTING.md):
//   [ElimArity], [WrongCaseInfo], [IllFormedBranch] and
//   [IncorrectPrimitive] carry their [pinductive]/[pconstructor]/judgment
//   components flattened.
// * Exceptions: every explainer raises (the printers of src/printing do).
//   [Not_found] caught by himsg is [@library.NotFound] (or an [Option] where
//   the MoonBit API returns one). The registered CErrors handlers cannot
//   raise: an error raised while explaining is rendered as OCaml's
//   [CErrors.print_gen] renders an exception raised by a printer
//   ("<in exception printer>: ... <original exception>: ...", see
//   [himsg_in_exception_printer]).
// * [Printer.safe_extern_wrapper] of src/printing returns a [Pp]; himsg
//   needs it on [Constrextern.extern_constr], so
//   [himsg_safe_extern_constr] inlines it (same reference fallback).
// * [with_diffs]: MoonBit core cannot read environment variables, so the
//   [HIDEDIFFFAILUREMSG] test behaves as if the variable were unset (the
//   failure is always notified).
// * Evaluation order: where OCaml evaluates the components of a tuple
//   built from two printer calls right to left ([pr_explicit_aux]), or the
//   operands of [++] / the arguments of [::] right to left and several of
//   them may raise or warn (e.g. [explain_unification_error],
//   [explain_evar_kind]), the right one is computed first (as in
//   src/printing).
// * [UGraph.explain_universe_inconsistency] takes a [Sorts.printer]
//   upstream; the kernel port takes a level printer and prints the other
//   sorts with [Sort::to_string]. [himsg_explain_universe_inconsistency]
//   is the OCaml function on a [SortPrinter] (the universe inconsistency
//   of the kernel port carries no printer of its own).
// * [QGraph.merge] and [QGraph.explain_elimination_error] are not ported
//   in src/kernel; they are ported here privately. The kernel port's
//   [QualityInconsistency] carries neither the constraint kind (always
//   [ElimTo], printed "->"), nor an alternative printer, nor an
//   explanation path: the explanation part is empty.
// * [Univ.Level.Set.elements] (an HMap) is the reverse of the set order
//   (see PORTING.md), so the levels of [UndeclaredUniverses] (an array in
//   set order) are printed reversed.

///|
/// [contract env sigma lc]: simplifies the typing context of Cases clauses
/// (let-ins bound to a [Rel] are substituted away, anonymous binders are
/// named).
fn himsg_contract(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lc : Array[@kernel.Constr],
) -> (@kernel.Env, Array[@kernel.Constr]) {
  let l : Ref[Array[@kernel.Constr]] = Ref([])
  let contract_context = (decl : @kernel.RelDecl, env : @kernel.Env) => {
    match decl {
      LocalDef(_, c_, _) if @engine.is_rel(sigma, c_) => {
        l.val = [@kernel.substl(l.val, c_)] + l.val
        env
      }
      _ => {
        let t = @kernel.substl(l.val, decl.get_type())
        let decl : @kernel.RelDecl = match decl {
          LocalAssum(na, _) =>
            LocalAssum(
              { ..na, name: @engine.named_hd(env, sigma, t, na.name), },
              t,
            )
          LocalDef(na, b, _) =>
            LocalDef(
              { ..na, name: @engine.named_hd(env, sigma, t, na.name), },
              @kernel.substl(l.val, b),
              t,
            )
        }
        l.val = [@engine.mk_rel(1)] + l.val.map(c => @kernel.lift(1, c))
        env.push_rel(decl)
      }
    }
  }
  let env = @engine.process_rel_context(contract_context, env)
  (env, lc.map(c => @kernel.substl(l.val, c)))
}

///|
fn himsg_contract2(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  a : @kernel.Constr,
  b : @kernel.Constr,
) -> (@kernel.Env, @kernel.Constr, @kernel.Constr) {
  match himsg_contract(env, sigma, [a, b]) {
    (env, [a, b]) => (env, a, b)
    _ => abort("Himsg.contract2")
  }
}

///|
fn himsg_contract3(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  a : @kernel.Constr,
  b : @kernel.Constr,
  c : @kernel.Constr,
) -> (@kernel.Env, @kernel.Constr, @kernel.Constr, @kernel.Constr) {
  match himsg_contract(env, sigma, [a, b, c]) {
    (env, [a, b, c]) => (env, a, b, c)
    _ => abort("Himsg.contract3")
  }
}

///|
fn himsg_contract4(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  a : @kernel.Constr,
  b : @kernel.Constr,
  c : @kernel.Constr,
  d : @kernel.Constr,
) -> (
  (@kernel.Env, @kernel.Constr, @kernel.Constr, @kernel.Constr),
  @kernel.Constr,
) {
  match himsg_contract(env, sigma, [a, b, c, d]) {
    (env, [a, b, c, d]) => ((env, a, b, c), d)
    _ => abort("Himsg.contract4")
  }
}

///|
fn himsg_contract1(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  a : @kernel.Constr,
  v : Array[@kernel.Constr],
) -> (@kernel.Env, @kernel.Constr, Array[@kernel.Constr]) {
  match himsg_contract(env, sigma, [a] + v) {
    (env, [a, .. l]) => (env, a, l.to_owned())
    _ => abort("Himsg.contract1")
  }
}

///|
/// [contract3' env sigma a b c e]
fn himsg_contract3_prime(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  a : @kernel.Constr,
  b : @kernel.Constr,
  c : @kernel.Constr,
  e : @pretyping.UnificationError,
) -> (
  (@kernel.Env, @kernel.Constr, @kernel.Constr, @kernel.Constr),
  @pretyping.UnificationError,
) raise @engine.DestKO {
  match e {
    OccurCheck(evk, d) => {
      let (x, d) = himsg_contract4(env, sigma, a, b, c, d)
      (x, OccurCheck(evk, d))
    }
    NotClean((evk, args), env_, d) => {
      let args = @engine.expand_existential(sigma, (evk, args))
      let (env_, d, args) = himsg_contract1(env_, sigma, d, args)
      let args = @clib.SList::of_full_array(args)
      (himsg_contract3(env, sigma, a, b, c), NotClean((evk, args), env_, d))
    }
    ConversionFailed(env_, t1, t2) => {
      let (env_, t1, t2) = himsg_contract2(env_, sigma, t1, t2)
      (himsg_contract3(env, sigma, a, b, c), ConversionFailed(env_, t1, t2))
    }
    IncompatibleInstances(env_, ev, t1, t2) => {
      let (env_, ev, t1, t2) = himsg_contract3(
        env_,
        sigma,
        @engine.mk_evar(ev),
        t1,
        t2,
      )
      let ev = @engine.dest_evar(sigma, ev)
      (
        himsg_contract3(env, sigma, a, b, c),
        IncompatibleInstances(env_, ev, t1, t2),
      )
    }
    NotSameArgSize
    | NotSameHead
    | NoCanonicalStructure
    | MetaOccurInBody(_)
    | InstanceNotSameType(_, _, _, _)
    | InstanceNotFunctionalType(_, _, _, _)
    | ProblemBeyondCapabilities
    | UnifUnivInconsistency(_) as x => (himsg_contract3(env, sigma, a, b, c), x)
    CannotSolveConstraint((pb, env_, t, u), x) => {
      let (env_, t, u) = himsg_contract2(env_, sigma, t, u)
      let (y, x) = himsg_contract3_prime(env, sigma, a, b, c, x)
      (y, CannotSolveConstraint((pb, env_, t, u), x))
    }
  }
}

// Ad-hoc reductions ------------------------------------------------------------

///|
fn himsg_j_nf_betaiotaevar(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
) -> @kernel.Judgment {
  { uj_val: j.uj_val, uj_type: @pretyping.nf_betaiota(env, sigma, j.uj_type), }
}

///|
fn himsg_jv_nf_betaiotaevar(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  jl : Array[@kernel.Judgment],
) -> Array[@kernel.Judgment] {
  jl.map(j => himsg_j_nf_betaiotaevar(env, sigma, j))
}

// Printers ---------------------------------------------------------------------

///|
/// Himsg's [pr_lconstr_env] (quoted).
fn himsg_pr_lconstr_env(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp raise {
  @lib.quote(@printing.pr_lconstr_env(env, sigma, c))
}

///|
/// Himsg's [pr_leconstr_env] (quoted).
fn himsg_pr_leconstr_env(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp raise {
  @lib.quote(@printing.pr_leconstr_env(env, sigma, c))
}

///|
/// Himsg's [pr_ljudge_env] (quoted).
fn himsg_pr_ljudge_env(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
) -> (@lib.Pp, @lib.Pp) raise {
  let (v, t) = @printing.pr_ljudge_env(env, sigma, j)
  (@lib.quote(v), @lib.quote(t))
}

///|
/// Himsg's [pr_global]: robust to missing global references.
fn himsg_pr_global(gr : @kernel.GlobRef) -> @lib.Pp {
  @printing.pr_global(gr) catch {
    _ => gr.print()
  }
}

///|
/// [prlist_with_sep sep pr l] with a raising [pr] (applied left to right).
fn[A] himsg_prlist_with_sep(
  sep : () -> @lib.Pp,
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let pps = []
  for x in l {
    pps.push(pr(x))
  }
  @lib.prlist_with_sep(sep, x => x, @list.List(pps))
}

///|
/// [pr_sequence pr l] with a raising [pr].
fn[A] himsg_pr_sequence(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let pps = []
  for x in l {
    pps.push(pr(x))
  }
  @lib.pr_sequence(x => x, @list.List(pps))
}

///|
/// [pr_enum pr l] with a raising [pr].
fn[A] himsg_pr_enum(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let pps = []
  for x in l {
    pps.push(pr(x))
  }
  @lib.pr_enum(x => x, @list.List(pps))
}

///|
/// [prvect_with_sep sep pr v] with a raising [pr].
fn[A] himsg_prvect_with_sep(
  sep : () -> @lib.Pp,
  pr : (A) -> @lib.Pp raise?,
  v : Array[A],
) -> @lib.Pp raise? {
  let pps = []
  for x in v {
    pps.push(pr(x))
  }
  @lib.prvect_with_sep(sep, x => x, pps)
}

///|
/// A canonisation procedure for constr such that comparing their
/// externalisation catches more equalities: replaces the names of the
/// outermost binders by [Anonymous].
fn himsg_canonize_constr(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr {
  fn canonize_binders(c : @kernel.Constr) -> @kernel.Constr {
    match @engine.kind(sigma, c) {
      Prod(x, t, b) => Prod({ ..x, name: Anonymous, }, t, b)
      Lambda(x, t, b) => Lambda({ ..x, name: Anonymous, }, t, b)
      LetIn(x, u, t, b) => LetIn({ ..x, name: Anonymous, }, u, t, b)
      _ => @engine.map_e(sigma, canonize_binders, c)
    }
  }

  canonize_binders(c)
}

///|
fn himsg_display_expr_eq(
  c1 : @interp.ConstrExpr,
  c2 : @interp.ConstrExpr,
) -> Bool {
  match (c1.v, c2.v) {
    (CHole(_) | CEvar(_), _) | (_, CEvar(_) | CHole(_)) => true
    _ =>
      @interp.constr_expr_eq_gen((a, b) => himsg_display_expr_eq(a, b), c1, c2)
  }
}

///|
/// [safe_extern_constr ~flags env sigma t]:
/// [Printer.safe_extern_wrapper] on [Constrextern.extern_constr].
fn himsg_safe_extern_constr(
  flags : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @interp.ConstrExpr? raise {
  let orig_extern_ref = @interp.get_extern_reference()
  let extern_ref = (loc : @lib.Loc?, vars, r) => {
    orig_extern_ref(None, vars, r) catch {
      e =>
        if @lib.CErrors::noncritical(e) {
          @printing.qualid_of_global(loc?, env, r)
        } else {
          raise e
        }
    }
  }
  @interp.set_extern_reference(extern_ref)
  let p = @interp.extern_constr(flags~, env, sigma, t) catch {
    e => {
      @interp.set_extern_reference(orig_extern_ref)
      if @lib.CErrors::noncritical(e) {
        return None
      } else {
        raise e
      }
    }
  }
  @interp.set_extern_reference(orig_extern_ref)
  Some(p)
}

///|
/// Tries to realize when the two terms, albeit different, are printed the
/// same.
fn himsg_display_eq(
  flags : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool raise {
  // terms are canonized, then their externalisation is compared
  // syntactically
  let t1 = himsg_canonize_constr(sigma, t1)
  let t2 = himsg_canonize_constr(sigma, t2)
  let ct1 = himsg_safe_extern_constr(flags, env, sigma, t1)
  let ct2 = himsg_safe_extern_constr(flags, env, sigma, t2)
  match (ct1, ct2) {
    (None, None) => false
    (Some(_), None) | (None, Some(_)) => false
    (Some(ct1), Some(ct2)) => himsg_display_expr_eq(ct1, ct2)
  }
}

///|
/// Adds some explicit printing flags if the two arguments are printed
/// alike.
fn himsg_pr_explicit_aux(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
  flags_list : ArrayView[@pretyping.PrintingFlags],
) -> (@lib.Pp, @lib.Pp) raise {
  match flags_list {
    [] => {
      // no specified flags: default
      let p2 = @printing.pr_leconstr_env(env, sigma, t2)
      let p1 = @printing.pr_leconstr_env(env, sigma, t1)
      (p1, p2)
    }
    [flags, .. rem] => {
      let equal = himsg_display_eq(flags, env, sigma, t1, t2)
      if equal {
        // The two terms are the same from the user point of view
        himsg_pr_explicit_aux(env, sigma, t1, t2, rem)
      } else {
        let ct1 = himsg_safe_extern_constr(flags, env, sigma, t1)
        let ct2 = himsg_safe_extern_constr(flags, env, sigma, t2)
        let pr = (c : @interp.ConstrExpr?) => {
          match c {
            None => @lib.str("??")
            Some(c) =>
              @printing.pr_lconstr_expr(
                flags=@printing.of_printing_flags(flags),
                env,
                sigma,
                c,
              )
          }
        }
        let p2 = pr(ct2)
        let p1 = pr(ct1)
        (p1, p2)
      }
    }
  }
}

///|
fn himsg_explicit_flags() -> Array[@pretyping.PrintingFlags] {
  let with_implicits = (flags : @pretyping.PrintingFlags) => {
    (
      { ..flags, extern_: { ..flags.extern_, implicits: true, }, } :
      @pretyping.PrintingFlags)
  }
  let with_universes = (flags : @pretyping.PrintingFlags) => {
    (
      { ..flags, detype: { ..flags.detype, universes: true, }, } :
      @pretyping.PrintingFlags)
  }
  let with_coe_nosymb = (flags : @pretyping.PrintingFlags) => {
    (
      {
        ..flags,
        extern_: { ..flags.extern_, coercions: true, notations: false, },
      } : @pretyping.PrintingFlags)
  }
  let flags = @pretyping.PrintingFlags::current()
  [
    flags, // First, try with the current flags
    with_implicits(flags), // Then with implicit
    with_universes(flags), // Then with universes
    with_universes(with_implicits(flags)), // With universes AND implicits
    with_implicits(with_coe_nosymb(flags)), // Then more!
    with_universes(with_implicits(with_coe_nosymb(flags))), // and more!
  ]
}

///|
fn himsg_with_diffs(pm : @lib.Pp, pn : @lib.Pp) -> (@lib.Pp, @lib.Pp) raise {
  if !show_diffs() {
    return (pm, pn)
  }
  @lib.diff_pp(tokenize_string=s => tokenize_string(s), pm, pn) catch {
    @lib.DiffFailure(msg) => {
      // OCaml: notified unless HIDEDIFFFAILUREMSG is set (see the header)
      notify_proof_diff_failure(msg)
      (pm, pn)
    }
    e => raise e
  }
}

///|
fn himsg_pr_explicit(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> (@lib.Pp, @lib.Pp) raise {
  let (p1, p2) = himsg_pr_explicit_aux(
    env,
    sigma,
    t1,
    t2,
    himsg_explicit_flags(),
  )
  let (p1, p2) = himsg_with_diffs(p1, p2)
  (@lib.quote(p1), @lib.quote(p2))
}

///|
fn himsg_pr_db(env : @kernel.Env, i : Int32) -> @lib.Pp {
  match env.lookup_rel_opt(i) {
    Some(decl) =>
      match decl.annot().name {
        Name(id) => @lib.str(id)
        Anonymous => @lib.str("<>")
      }
    None => @lib.str("UNBOUND_REL_") + @lib.int(i)
  }
}

///|
/// [Sorts.Quality.Constants.pr]
fn himsg_pr_qconst(q : @kernel.QConst) -> @lib.Pp {
  match q {
    QProp => @lib.str("Prop")
    QSProp => @lib.str("SProp")
    QType => @lib.str("Type")
  }
}

///|
/// [UVars.Variance.pr]
fn himsg_pr_variance(v : @kernel.Variance) -> @lib.Pp {
  match v {
    VIrrelevant => @lib.str("*")
    VCovariant => @lib.str("+")
    VInvariant => @lib.str("=")
  }
}

///|
/// [UGraph.explain_universe_inconsistency printer err] (see the header).
fn himsg_explain_universe_inconsistency(
  printer : @engine.SortPrinter,
  err : @kernel.UniverseInconsistency,
) -> @lib.Pp {
  match err {
    UniverseInconsistency(o, u, v, p) => {
      let pr_uni = (s : @kernel.Sort) => {
        match s {
          Set => @lib.str("Set")
          Prop => @lib.str("Prop")
          SProp => @lib.str("SProp")
          Type(u) => @engine.pr_universe(printer.pru, u)
          VSort(_) | GSort(_) => @engine.pr_sort(printer, s)
        }
      }
      let pr_rel = (k : @kernel.ConstraintKind) => {
        match k {
          Eq => @lib.str("=")
          Lt => @lib.str("<")
          Le => @lib.str("<=")
        }
      }
      let reason = match p {
        None => @lib.mt()
        Some(Other(p)) => @lib.spc() + p
        Some(Path(p)) => {
          let (pstart, p) = p.force()
          if p.is_empty() {
            @lib.mt()
          } else {
            let mut acc = @lib.mt()
            for rv in p {
              acc = acc +
                @lib.spc() +
                pr_rel(rv.0) +
                @lib.str(" ") +
                (printer.pru)(rv.1)
            }
            @lib.str(" because") + @lib.spc() + (printer.pru)(pstart) + acc
          }
        }
      }
      @lib.str("Cannot enforce") +
      @lib.spc() +
      pr_uni(u) +
      @lib.spc() +
      pr_rel(o) +
      @lib.spc() +
      pr_uni(v) +
      reason
    }
  }
}

///|
/// [QGraph.explain_elimination_error defprv err] (see the header).
fn himsg_explain_elimination_error(
  defprv : @engine.QualityPrinter,
  err : @kernel.EliminationError,
) -> @lib.Pp {
  let pr = (q : @kernel.Quality) => @engine.pr_quality(defprv, q)
  match err {
    IllegalConstraintFromSProp(q) =>
      @lib.str(
        "Enforcing elimination constraints from SProp to any other sort is not allowed. ",
      ) +
      @lib.brk(1, 0) +
      @lib.str("This expression would enforce that SProp eliminates to ") +
      pr(q) +
      @lib.str(".")
    IllegalConstantConstraint(q1, q2) =>
      @lib.str(
        "Enforcing elimination constraints between constant sorts (Type, Prop or SProp) is not allowed.",
      ) +
      @lib.brk(1, 0) +
      @lib.str("Here: ") +
      himsg_pr_qconst(q1) +
      @lib.str(" and ") +
      himsg_pr_qconst(q2) +
      @lib.str(".")
    CreatesForbiddenPath(q1, q2) =>
      @lib.str(
        "This expression would enforce a non-declared elimination constraint between",
      ) +
      @lib.spc() +
      pr(q1) +
      @lib.spc() +
      @lib.str("and") +
      @lib.spc() +
      pr(q2)
    MultipleDominance(q1, qv, q2) => {
      let pr_elim = (q : @kernel.Quality) => {
        pr(q) + @lib.spc() + @lib.str("->") + @lib.spc() + pr(qv)
      }
      @lib.str("This expression enforces") +
      @lib.spc() +
      pr_elim(q1) +
      @lib.spc() +
      @lib.str("and") +
      @lib.spc() +
      pr_elim(q2) +
      @lib.spc() +
      @lib.str("which might make type-checking undecidable")
    }
    QualityInconsistency(q1, q2) =>
      // [ElimConstraint.pr_kind ElimTo] is "->"; no explanation is
      // available (see the header)
      @lib.str("The quality constraints are inconsistent: ") +
      @lib.str("cannot enforce") +
      @lib.spc() +
      pr(q1) +
      @lib.spc() +
      @lib.str("->") +
      @lib.spc() +
      pr(q2) +
      @lib.spc() +
      @lib.mt()
  }
}

///|
/// [QGraph.merge g g']
fn himsg_qgraph_merge(
  g : @kernel.QGraph,
  g_ : @kernel.QGraph,
) -> @kernel.QGraph raise {
  let qs = g_.domain()
  let mut g = g
  for q in qs {
    // [try add_quality q acc with _ -> acc]: the kernel port aborts where
    // OCaml raises [AlreadyDeclared] (a quality of [g]'s domain, which
    // includes the constants) or fails an assertion ([QConstant]), so these
    // cases are skipped before the call
    if q is QConstant(_) || g.domain().contains(q) {
      continue
    }
    g = g.add_quality(q) catch { _ => g }
  }
  for q in qs {
    for q_ in qs {
      if g_.eliminates_to(q, q_) {
        g = g.enforce_eliminates_to(q, q_)
      }
    }
  }
  g
}

// Kernel type errors -------------------------------------------------------------

///|
fn himsg_explain_unbound_rel(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32,
) -> @lib.Pp raise {
  if n > 0 {
    let pe = @printing.pr_ne_context_of(@lib.str("In environment"), env, sigma)
    @lib.str("Unbound reference: ") +
    pe +
    @lib.str("The reference ") +
    @lib.int(n) +
    @lib.str(" is free.")
  } else {
    @lib.str("Invalid Rel ") +
    @lib.int(n) +
    (if n == 0 {
      @lib.str(": local references are 1-indexed")
    } else {
      @lib.mt()
    }) +
    @lib.str(" (bugged tactic?).")
  }
}

///|
fn himsg_explain_unbound_var(_env : @kernel.Env, v : String) -> @lib.Pp {
  let pvar = @lib.str(v)
  @lib.str("No such section variable or assumption: ") + pvar + @lib.str(".")
}

///|
fn himsg_explain_not_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
) -> @lib.Pp raise {
  let pe = @printing.pr_ne_context_of(@lib.str("In environment"), env, sigma)
  let (pc, pt) = himsg_pr_ljudge_env(env, sigma, j)
  pe +
  @lib.str("The term") +
  @lib.brk(1, 1) +
  pc +
  @lib.spc() +
  @lib.str("has type") +
  @lib.spc() +
  pt +
  @lib.spc() +
  @lib.str("which should be Set, Prop or Type.")
}

///|
fn himsg_explain_bad_assumption(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
) -> @lib.Pp raise {
  let pe = @printing.pr_ne_context_of(@lib.str("In environment"), env, sigma)
  let (pc, pt) = himsg_pr_ljudge_env(env, sigma, j)
  pe +
  @lib.str("Cannot declare a variable or hypothesis over the term") +
  @lib.brk(1, 1) +
  pc +
  @lib.spc() +
  @lib.str("of type") +
  @lib.spc() +
  pt +
  @lib.spc() +
  @lib.str("because this term is not a type.")
}

///|
fn himsg_explain_reference_variables(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  id : String,
  c : @kernel.GlobRef,
) -> @lib.Pp {
  himsg_pr_global(c) +
  @lib.strbrk(" depends on the section variable ") +
  @lib.str(id) +
  (if env.mem_named(id) {
    @lib.strbrk(" but ") +
    @lib.str(id) +
    @lib.strbrk(
      " in the current context does not refer to the section variable of the same name.",
    )
  } else {
    @lib.strbrk(" which is not declared in the current context.")
  })
}

///|
fn himsg_explain_elim_arity(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ind : (@kernel.Inductive, @kernel.Instance),
  c : @kernel.Constr?,
  okinds : @kernel.Sort?,
) -> @lib.Pp raise {
  let env = @engine.make_all_name_different(env, sigma)
  let specif = @kernel.lookup_mind_specif(env, ind.0)
  let (_, mip) = specif
  let pi = {
    let pp = (_ : Unit) => @printing.pr_pinductive(env, sigma, ind)
    match mip.mind_squashed {
      None | Some(AlwaysSquashed) => pp(())
      Some(SometimesSquashed(_)) =>
        // universe instance matters, so print it regardless of Printing
        // Universes
        @lib.Flags::with_option(@pretyping.print_universes, pp, ())
    }
  }
  let pc = match c {
    None => None
    Some(c) => Some(himsg_pr_leconstr_env(env, sigma, c))
  }
  let msg = match okinds {
    None => @lib.str("ill-formed elimination predicate.")
    Some(sp) => {
      let env0 = env
      let ppt = (ppunivs : Bool) => {
        let pp = (_ : Unit) => {
          himsg_pr_leconstr_env(
            env0,
            sigma,
            @engine.mk_sort(@engine.ESorts::make(sp)),
          )
        }
        if ppunivs {
          @lib.Flags::with_option(@pretyping.print_universes, pp, ())
        } else {
          pp(())
        }
      }
      let g = himsg_qgraph_merge(env.qualities(), sigma.elim_graph())
      let env = env.set_qualities(g)
      let squash = match @kernel.is_squashed(env, specif, ind.1) {
        Some(s) => s
        None => abort("Himsg.explain_elim_arity: Option.get")
      }
      match squash {
        SquashToSet => {
          let ppt = ppt(false)
          @lib.hov(
            0,
            @lib.str("the return type has sort") +
            @lib.spc() +
            ppt +
            @lib.spc() +
            @lib.str("while it should be SProp, Prop or Set."),
          ) +
          @lib.fnl() +
          @lib.hov(
            0,
            @lib.str("Elimination of an inductive object of sort Set") +
            @lib.spc() +
            @lib.str("is not allowed on a predicate in sort ") +
            ppt +
            @lib.fnl() +
            @lib.str("because") +
            @lib.spc() +
            @lib.str(
              "strong elimination on non-small inductive types leads to paradoxes.",
            ),
          )
        }
        SquashToQuality(QConstant(QSProp | QProp as squashq)) => {
          let ppt = ppt(false)
          let (inds, sorts, explain) = match squashq {
            QSProp =>
              (
                "SProp", "SProp", "strict proofs can be eliminated only to build strict proofs",
              )
            QProp =>
              (
                "Prop", "SProp or Prop", "proofs can be eliminated only to build proofs",
              )
            QType => abort("Himsg.explain_elim_arity")
          }
          @lib.hov(
            0,
            @lib.str("the return type has sort") +
            @lib.spc() +
            ppt +
            @lib.spc() +
            @lib.str("while it should be ") +
            @lib.str(sorts) +
            @lib.str("."),
          ) +
          @lib.fnl() +
          @lib.hov(
            0,
            @lib.str("Elimination of an inductive object of sort ") +
            @lib.str(inds) +
            @lib.spc() +
            @lib.str("is not allowed on a predicate in sort ") +
            ppt +
            @lib.fnl() +
            @lib.str("because") +
            @lib.spc() +
            @lib.str(explain) +
            @lib.str("."),
          )
        }
        SquashToQuality(QConstant(QType)) => {
          let ppt = ppt(true)
          @lib.hov(
            0,
            @lib.str("the return type has sort") +
            @lib.spc() +
            ppt +
            @lib.spc() +
            @lib.str("while it may not be of a variable sort quality."),
          ) +
          @lib.fnl() +
          @lib.hov(
            0,
            @lib.str(
              "Elimination of a sort polymorphic inductive object instantiated to sort Type",
            ) +
            @lib.spc() +
            // NB: this restriction is only for forward compat with possible
            // future sort qualities
            @lib.str(
              "is not allowed on a predicate in a variable sort quality.",
            ),
          )
        }
        SquashToQuality(QVar(_) | QGlobal(_) as squashq) => {
          let ppt = ppt(true)
          @lib.hov(
            0,
            @lib.str("the return type has sort") +
            @lib.spc() +
            ppt +
            @lib.spc() +
            @lib.str("while it should be in a sort ") +
            @engine.pr_quality(sigma.quality_printer(), squashq) +
            @lib.str(" eliminates to."),
          ) +
          @lib.fnl() +
          @lib.hov(
            0,
            @lib.str(
              "Elimination of a sort polymorphic inductive object instantiated to a variable sort quality",
            ) +
            @lib.spc() +
            @lib.str(
              "is only allowed on itself or with an explicit elimination constraint to the target sort.",
            ),
          )
        }
      }
    }
  }
  @lib.hov(
    0,
    @lib.str("Incorrect elimination") +
    (match pc {
      None => @lib.mt()
      Some(pc) => @lib.str(" of") + @lib.spc() + pc
    }) +
    @lib.spc() +
    @lib.str("in the inductive type") +
    @lib.spc() +
    @lib.quote(pi) +
    @lib.str(":"),
  ) +
  @lib.fnl() +
  msg
}

///|
fn himsg_explain_case_not_inductive(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cj : @kernel.Judgment,
) -> @lib.Pp raise {
  let env = @engine.make_all_name_different(env, sigma)
  let pc = himsg_pr_leconstr_env(env, sigma, cj.uj_val)
  let pct = himsg_pr_leconstr_env(env, sigma, cj.uj_type)
  match @engine.kind(sigma, cj.uj_type) {
    Evar(_, _) => @lib.str("Cannot infer a type for this expression.")
    _ =>
      @lib.str("The term") +
      @lib.brk(1, 1) +
      pc +
      @lib.spc() +
      @lib.str("has type") +
      @lib.brk(1, 1) +
      pct +
      @lib.spc() +
      @lib.str("which is not a (co-)inductive type.")
  }
}

///|
fn himsg_explain_case_on_private_ind(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  ind : @kernel.Inductive,
) -> @lib.Pp raise {
  @lib.str("Case analysis on private inductive ") +
  @printing.pr_inductive(env, ind) +
  @lib.str(" is not allowed.")
}

///|
fn himsg_explain_number_branches(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cj : @kernel.Judgment,
  expn : Int32,
) -> @lib.Pp raise {
  let env = @engine.make_all_name_different(env, sigma)
  let pc = himsg_pr_leconstr_env(env, sigma, cj.uj_val)
  let pct = himsg_pr_leconstr_env(env, sigma, cj.uj_type)
  @lib.str("Matching on term") +
  @lib.brk(1, 1) +
  pc +
  @lib.spc() +
  @lib.str("of type") +
  @lib.brk(1, 1) +
  pct +
  @lib.spc() +
  @lib.str("expects ") +
  @lib.int(expn) +
  @lib.str(" branches.")
}

///|
fn himsg_explain_ill_formed_case_params(
  _env : @kernel.Env,
  _sigma : @engine.EvarMap,
) -> @lib.Pp {
  @lib.str("Ill formed case parameters (bugged tactic?).")
}

///|
fn himsg_explain_ill_formed_branch(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  ci : (@kernel.Constructor, @kernel.Instance),
  actty : @kernel.Constr,
  expty : @kernel.Constr,
) -> @lib.Pp raise {
  let simp = (t : @kernel.Constr) => @pretyping.nf_betaiota(env, sigma, t)
  let env = @engine.make_all_name_different(env, sigma)
  let pc = himsg_pr_leconstr_env(env, sigma, c)
  let (pa, pe) = himsg_pr_explicit(env, sigma, simp(actty), simp(expty))
  @lib.strbrk("In pattern-matching on term") +
  @lib.brk(1, 1) +
  pc +
  @lib.spc() +
  @lib.strbrk("the branch for constructor") +
  @lib.spc() +
  @lib.quote(@printing.pr_pconstructor(env, sigma, ci)) +
  @lib.spc() +
  @lib.str("has type") +
  @lib.brk(1, 1) +
  pa +
  @lib.spc() +
  @lib.str("which should be") +
  @lib.brk(1, 1) +
  pe +
  @lib.str(".")
}

///|
fn himsg_explain_bad_proj_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cj : @kernel.Judgment,
  p : @kernel.Projection,
) -> @lib.Pp raise {
  let pc = himsg_pr_leconstr_env(env, sigma, cj.uj_val)
  let pct = himsg_pr_leconstr_env(env, sigma, cj.uj_type)
  let rcd = himsg_pr_global(IndRef(p.inductive()))
  @lib.str("The term") +
  @lib.brk(1, 1) +
  pc +
  @lib.spc() +
  @lib.str("has type") +
  @lib.brk(1, 1) +
  pct +
  @lib.spc() +
  @lib.str("which is not an instance of record type ") +
  rcd +
  @lib.str(".")
}

///|
fn himsg_explain_generalization(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  nvar : (@kernel.Name, @kernel.Constr),
  j : @kernel.Judgment,
) -> @lib.Pp raise {
  let (name, var_) = nvar
  let pe = @printing.pr_ne_context_of(@lib.str("In environment"), env, sigma)
  let pv = @printing.pr_letype_env(env, sigma, var_)
  let (pc, pt) = himsg_pr_ljudge_env(
    @engine.push_rel_assum(
      (@kernel.BinderAnnot::make(name, @engine.ERelevance::relevant()), var_),
      env,
    ),
    sigma,
    j,
  )
  pe +
  @lib.str("Cannot generalize") +
  @lib.brk(1, 1) +
  pv +
  @lib.spc() +
  @lib.str("over") +
  @lib.brk(1, 1) +
  pc +
  @lib.str(",") +
  @lib.spc() +
  @lib.str("it has type") +
  @lib.spc() +
  pt +
  @lib.spc() +
  @lib.str("which should be Set, Prop or Type.")
}

///|
/// The [aux] of [explain_unification_error] ([env] is the environment of
/// the error being explained).
fn himsg_unification_error_aux(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p1 : @kernel.Constr,
  p2 : @kernel.Constr,
  e : @pretyping.UnificationError,
) -> @list.List[@lib.Pp] raise {
  match e {
    OccurCheck(evk, rhs) => {
      // OCaml evaluates the operands of [++] right to left
      let prhs = himsg_pr_leconstr_env(env, sigma, rhs)
      let pevk = @printing.pr_existential_key(env, sigma, evk)
      @list.List([
        @lib.str("cannot define ") +
        @lib.quote(pevk) +
        @lib.strbrk(" with term ") +
        prhs +
        @lib.strbrk(" that would depend on itself"),
      ])
    }
    NotClean((evk, args), env, c) => {
      let args = @engine.expand_existential(sigma, (evk, args))
      let env = @engine.make_all_name_different(env, sigma)
      // OCaml evaluates the operands of [++] right to left
      let pargs = if args.is_empty() {
        @lib.mt()
      } else {
        @lib.strbrk(": available arguments are ") +
        himsg_pr_sequence(
          c => himsg_pr_leconstr_env(env, sigma, c),
          @list.List(args).rev(),
        )
      }
      let pc = himsg_pr_leconstr_env(env, sigma, c)
      let pevk = @printing.pr_existential_key(env, sigma, evk)
      @list.List([
        @lib.str("cannot instantiate ") +
        @lib.quote(pevk) +
        @lib.strbrk(" because ") +
        pc +
        @lib.strbrk(" is not in its scope") +
        pargs,
      ])
    }
    NotSameArgSize | NotSameHead | NoCanonicalStructure =>
      // Error speaks from itself
      @list.List([])
    ConversionFailed(env, t1, t2) => {
      let t1 = @pretyping.nf_betaiota(env, sigma, t1)
      let t2 = @pretyping.nf_betaiota(env, sigma, t2)
      if @engine.eq_constr_e(sigma, t1, p1) &&
        @engine.eq_constr_e(sigma, t2, p2) {
        return @list.List([])
      }
      let env = @engine.make_all_name_different(env, sigma)
      if !@engine.eq_constr_e(sigma, t1, p1) ||
        !@engine.eq_constr_e(sigma, t2, p2) {
        let (t1, t2) = himsg_pr_explicit(env, sigma, t1, t2)
        @list.List([@lib.str("cannot unify ") + t1 + @lib.strbrk(" and ") + t2])
      } else {
        @list.List([])
      }
    }
    IncompatibleInstances(env, ev, t1, t2) => {
      let env = @engine.make_all_name_different(env, sigma)
      let ev = himsg_pr_leconstr_env(env, sigma, @engine.mk_evar(ev))
      let t1 = @pretyping.nf_betaiota(env, sigma, t1)
      let t2 = @pretyping.nf_betaiota(env, sigma, t2)
      let (t1, t2) = himsg_pr_explicit(env, sigma, t1, t2)
      @list.List([
        ev +
        @lib.strbrk(" has otherwise to unify with ") +
        t1 +
        @lib.str(" which is incompatible with ") +
        t2,
      ])
    }
    MetaOccurInBody(evk) =>
      @list.List([
        @lib.str("instance for ") +
        @lib.quote(@printing.pr_existential_key(env, sigma, evk)) +
        @lib.strbrk(" refers to a metavariable - please report your example") +
        @lib.strbrk("at ") +
        @lib.str(@lib.wwwbugtracker) +
        @lib.str("."),
      ])
    InstanceNotSameType(evk, env, Some(t), u) => {
      let (t, u) = himsg_pr_explicit(env, sigma, t, u)
      @list.List([
        @lib.str("unable to find a well-typed instantiation for ") +
        @lib.quote(@printing.pr_existential_key(env, sigma, evk)) +
        @lib.strbrk(": cannot ensure that ") +
        t +
        @lib.strbrk(" is a subtype of ") +
        u,
      ])
    }
    InstanceNotSameType(evk, env, None, u) => {
      let u = himsg_pr_leconstr_env(env, sigma, u)
      @list.List([
        @lib.str("unable to find a well-typed instantiation for ") +
        @lib.quote(@printing.pr_existential_key(env, sigma, evk)) +
        @lib.strbrk(" of type ") +
        u,
      ])
    }
    InstanceNotFunctionalType(evk, env, f, u) => {
      let env = @engine.make_all_name_different(env, sigma)
      let f = himsg_pr_leconstr_env(env, sigma, f)
      let u = himsg_pr_leconstr_env(env, sigma, u)
      @list.List([
        @lib.str("unable to find a well-typed instantiation for ") +
        @lib.quote(@printing.pr_existential_key(env, sigma, evk)) +
        @lib.strbrk(": ") +
        f +
        @lib.strbrk(" is expected to have a functional type but it has type ") +
        u,
      ])
    }
    UnifUnivInconsistency(p) =>
      @list.List([
        @lib.str("universe inconsistency: ") +
        himsg_explain_universe_inconsistency(sigma.sort_printer(), p),
      ])
    CannotSolveConstraint((_, env_, t, u), e) => {
      let env_ = @engine.make_all_name_different(env_, sigma)
      // OCaml evaluates the arguments of [::] and the operands of [++]
      // right to left
      let rest = himsg_unification_error_aux(env, sigma, t, u, e)
      let pu = himsg_pr_leconstr_env(env_, sigma, u)
      let pt = himsg_pr_leconstr_env(env_, sigma, t)
      let pp = @lib.strbrk("cannot satisfy constraint ") +
        pt +
        @lib.str(" == ") +
        pu
      rest.prepend(pp)
    }
    ProblemBeyondCapabilities => @list.List([])
  }
}

///|
fn himsg_explain_unification_error(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p1 : @kernel.Constr,
  p2 : @kernel.Constr,
  e : @pretyping.UnificationError?,
) -> @lib.Pp raise {
  match e {
    None => @lib.mt()
    Some(e) =>
      match himsg_unification_error_aux(env, sigma, p1, p2, e) {
        Empty => @lib.mt()
        l =>
          @lib.spc() +
          @lib.str("(") +
          @lib.prlist_with_sep(@lib.pr_semicolon, x => x, l) +
          @lib.str(")")
      }
  }
}

///|
fn himsg_explain_actual_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
  t : @kernel.Constr,
  reason : @pretyping.UnificationError?,
) -> @lib.Pp raise {
  let env = @engine.make_all_name_different(env, sigma)
  let j = himsg_j_nf_betaiotaevar(env, sigma, j)
  let t = @pretyping.nf_betaiota(env, sigma, t)
  // Actually print
  let pe = @printing.pr_ne_context_of(@lib.str("In environment"), env, sigma)
  let pc = himsg_pr_leconstr_env(env, sigma, j.uj_val)
  let (pt, pct) = himsg_pr_explicit(env, sigma, t, j.uj_type)
  let ppreason = himsg_explain_unification_error(
    env,
    sigma,
    j.uj_type,
    t,
    reason,
  )
  pe +
  @lib.hov(
    0,
    @lib.str("The term") +
    @lib.brk(1, 1) +
    pc +
    @lib.spc() +
    @lib.str("has type") +
    @lib.brk(1, 1) +
    pct +
    @lib.spc() +
    @lib.str("while it is expected to have type") +
    @lib.brk(1, 1) +
    pt +
    ppreason +
    @lib.str("."),
  )
}

///|
fn himsg_explain_incorrect_primitive(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @kernel.OpOrType,
  t : @kernel.Constr,
  exp : @kernel.Constr,
) -> @lib.Pp raise {
  let env = @engine.make_all_name_different(env, sigma)
  let t = @pretyping.nf_betaiota(env, sigma, t)
  let exp = @pretyping.nf_betaiota(env, sigma, exp)
  // Actually print
  let pe = @printing.pr_ne_context_of(@lib.str("In environment"), env, sigma)
  let (pt, pct) = himsg_pr_explicit(env, sigma, exp, t)
  pe +
  @lib.hov(
    0,
    @lib.str("The primitive") +
    @lib.brk(1, 1) +
    @lib.str(p.to_string()) +
    @lib.spc() +
    @lib.str("has type") +
    @lib.brk(1, 1) +
    pct +
    @lib.spc() +
    @lib.str("while it is expected to have type") +
    @lib.brk(1, 1) +
    pt +
    @lib.str("."),
  )
}

///|
fn himsg_explain_cant_apply_bad_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  error? : @pretyping.UnificationError,
  t : (Int32, @kernel.Constr, @kernel.Constr),
  rator : @kernel.Judgment,
  randl : Array[@kernel.Judgment],
) -> @lib.Pp raise {
  let (n, exptyp, actualtyp) = t
  let randl = himsg_jv_nf_betaiotaevar(env, sigma, randl)
  let actualtyp = @pretyping.nf_betaiota(env, sigma, actualtyp)
  let env = @engine.make_all_name_different(env, sigma)
  let error = himsg_explain_unification_error(
    env, sigma, actualtyp, exptyp, error,
  )
  let (actualtyp, exptyp) = himsg_pr_explicit(env, sigma, actualtyp, exptyp)
  let nargs = randl.length()
  let (pr, prt) = himsg_pr_ljudge_env(env, sigma, rator)
  let term_string1 = @lib.str(@clib.CString::plural(nargs, "term"))
  let term_string2 = if nargs > 1 {
    @lib.str("The ") + @lib.pr_nth(n) + @lib.str(" term")
  } else {
    @lib.str("This term")
  }
  let appl = himsg_prvect_with_sep(
    @lib.fnl,
    (c : @kernel.Judgment) => {
      let (pc, pct) = himsg_pr_ljudge_env(env, sigma, c)
      @lib.hov(2, pc + @lib.spc() + @lib.str(": ") + pct)
    },
    randl,
  )
  @lib.str("Illegal application: ") +
  @lib.fnl() +
  @lib.str("The term") +
  @lib.brk(1, 1) +
  pr +
  @lib.spc() +
  @lib.str("of type") +
  @lib.brk(1, 1) +
  prt +
  @lib.spc() +
  @lib.str("cannot be applied to the ") +
  term_string1 +
  @lib.fnl() +
  @lib.str(" ") +
  @lib.v(0, appl) +
  @lib.fnl() +
  term_string2 +
  @lib.str(" has type") +
  @lib.brk(1, 1) +
  actualtyp +
  @lib.spc() +
  @lib.str("which should be a subtype of") +
  @lib.brk(1, 1) +
  exptyp +
  @lib.str(".") +
  error
}

///|
fn himsg_explain_cant_apply_not_functional(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rator : @kernel.Judgment,
  randl : Array[@kernel.Judgment],
) -> @lib.Pp raise {
  let env = @engine.make_all_name_different(env, sigma)
  let nargs = randl.length()
  let pr = himsg_pr_leconstr_env(env, sigma, rator.uj_val)
  let prt = himsg_pr_leconstr_env(env, sigma, rator.uj_type)
  let appl = himsg_prvect_with_sep(
    @lib.fnl,
    (c : @kernel.Judgment) => {
      let pc = himsg_pr_leconstr_env(env, sigma, c.uj_val)
      let pct = himsg_pr_leconstr_env(env, sigma, c.uj_type)
      @lib.hov(2, pc + @lib.spc() + @lib.str(": ") + pct)
    },
    randl,
  )
  @lib.str("Illegal application (Non-functional construction): ") +
  @lib.fnl() +
  @lib.str("The expression") +
  @lib.brk(1, 1) +
  pr +
  @lib.spc() +
  @lib.str("of type") +
  @lib.brk(1, 1) +
  prt +
  @lib.spc() +
  @lib.str("cannot be applied to the ") +
  @lib.str(@clib.CString::plural(nargs, "term")) +
  @lib.fnl() +
  @lib.str(" ") +
  @lib.v(0, appl)
}

///|
fn himsg_explain_unexpected_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  actual_type : @kernel.Constr,
  expected_type : @kernel.Constr,
  e : @pretyping.UnificationError,
) -> @lib.Pp raise {
  let (pract, prexp) = himsg_pr_explicit(env, sigma, actual_type, expected_type)
  @lib.str("Found type") +
  @lib.spc() +
  pract +
  @lib.spc() +
  @lib.str("where") +
  @lib.spc() +
  prexp +
  @lib.str(" was expected") +
  himsg_explain_unification_error(
    env,
    sigma,
    actual_type,
    expected_type,
    Some(e),
  ) +
  @lib.str(".")
}

///|
fn himsg_explain_not_product(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp raise {
  let pr = @printing.pr_econstr_env(env, sigma, c)
  @lib.str("The type of this term is a product") +
  @lib.spc() +
  @lib.str("while it is expected to be") +
  (if @engine.is_type(sigma, c) {
    @lib.str(" a sort")
  } else {
    @lib.brk(1, 1) + pr
  }) +
  @lib.str(".")
}

///|
fn himsg_fix_called(
  names : Array[@kernel.BinderAnnot],
  j : Int32,
  i : Int32,
) -> @lib.Pp {
  match names[j].name {
    Name(id) => @lib.str(id)
    Anonymous => @lib.str("the ") + @lib.pr_nth(i) + @lib.str(" definition")
  }
}

///|
fn himsg_explain_ill_formed_fix_body(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  names : Array[@kernel.BinderAnnot],
  i : Int32,
  err : @kernel.FixGuardError,
) -> @lib.Pp raise {
  match err {
    // Fixpoint guard errors
    NotEnoughAbstractionInFixBody(k) =>
      @lib.str("Not enough abstractions in the definition:") +
      @lib.brk(1, 0) +
      @lib.str("expected at least ") +
      @lib.str((k + 1).to_string()) +
      @lib.str(" according to the \"struct\" annotation")
    RecCallInFixBinderType =>
      @lib.strbrk(
        "Disallowed recursive occurrence in the abstractions before the principal argument",
      )
    RecursionNotOnInductiveType(c) =>
      @lib.str("Recursive definition on") +
      @lib.spc() +
      himsg_pr_leconstr_env(env, sigma, c) +
      @lib.spc() +
      @lib.str("which should be a recursive inductive type")
    RecursionOnIllegalTerm(j, (arg_env, arg), le_lt) => {
      let arg_env = @engine.make_all_name_different(arg_env, sigma)
      let called = himsg_fix_called(names, j, i)
      let pr_db = (x : Int32) => @lib.quote(himsg_pr_db(env, x))
      let vars = match le_lt() {
        ([], []) => abort("Himsg.explain_ill_formed_fix_body")
        ([x], []) => @lib.str("a subterm of ") + pr_db(x)
        (le, []) =>
          @lib.str("a subterm of the following variables: ") +
          @lib.pr_sequence(pr_db, @list.List(le))
        (_, [x]) => pr_db(x)
        (_, lt) =>
          @lib.str("one of the following variables: ") +
          @lib.pr_sequence(pr_db, @list.List(lt))
      }
      @lib.str("Recursive call to ") +
      called +
      @lib.spc() +
      @lib.strbrk("has principal argument equal to") +
      @lib.spc() +
      himsg_pr_leconstr_env(arg_env, sigma, arg) +
      @lib.strbrk(" instead of ") +
      vars
    }
    NotEnoughArgumentsForFixCall(j) => {
      let called = himsg_fix_called(names, j, i)
      @lib.str("Recursive call to ") +
      called +
      @lib.str(" has not enough arguments")
    }
    FixpointOnNonEliminable(s, s_) => {
      let pr_sort = (u : @kernel.Sort) => {
        @lib.quote(
          @lib.Flags::with_option(
            @pretyping.print_universes,
            u => @printing.pr_sort(sigma, u),
            u,
          ),
        )
      }
      @lib.str("Cannot define a fixpoint") +
      @lib.brk(1, 0) +
      @lib.str("with principal argument living in sort ") +
      pr_sort(s) +
      @lib.brk(1, 0) +
      @lib.str("to produce a value in sort ") +
      pr_sort(s_) +
      @lib.brk(1, 0) +
      @lib.str("because ") +
      pr_sort(s) +
      @lib.str(" does not eliminate to ") +
      pr_sort(s_)
    }
  }
}

///|
fn himsg_explain_ill_formed_cofix_body(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  err : @kernel.CoFixGuardError,
) -> @lib.Pp raise {
  match err {
    // CoFixpoint guard errors
    CodomainNotInductiveType(c) =>
      @lib.str("The codomain is") +
      @lib.spc() +
      himsg_pr_leconstr_env(env, sigma, c) +
      @lib.spc() +
      @lib.str("which should be a coinductive type")
    NestedRecursiveOccurrences => @lib.str("Nested recursive occurrences")
    UnguardedRecursiveCall(c) =>
      @lib.str("Unguarded recursive call in") +
      @lib.spc() +
      himsg_pr_leconstr_env(env, sigma, c)
    RecCallInTypeOfAbstraction(c) =>
      @lib.str("Recursive call forbidden in the domain of an abstraction:") +
      @lib.spc() +
      himsg_pr_leconstr_env(env, sigma, c)
    RecCallInNonRecArgOfConstructor(c) =>
      @lib.str("Recursive call on a non-recursive argument of constructor") +
      @lib.spc() +
      himsg_pr_leconstr_env(env, sigma, c)
    RecCallInTypeOfDef(c) =>
      @lib.str("Recursive call forbidden in the type of a recursive definition") +
      @lib.spc() +
      himsg_pr_leconstr_env(env, sigma, c)
    RecCallInNonMainMutual(c) =>
      @lib.str(
        "Recursive call forbidden in non-main cofix in nested mutual cofixpoints",
      ) +
      @lib.spc() +
      himsg_pr_leconstr_env(env, sigma, c)
    RecCallInCaseFun(c) =>
      @lib.str("Invalid recursive call in a branch of") +
      @lib.spc() +
      himsg_pr_leconstr_env(env, sigma, c)
    RecCallInCaseArg(c) =>
      @lib.str("Invalid recursive call in the argument of \"match\" in") +
      @lib.spc() +
      himsg_pr_leconstr_env(env, sigma, c)
    RecCallInCasePred(c) =>
      @lib.str(
        "Invalid recursive call in the \"return\" clause of \"match\" in",
      ) +
      @lib.spc() +
      himsg_pr_leconstr_env(env, sigma, c)
    NotGuardedForm(c) =>
      @lib.str("Sub-expression ") +
      himsg_pr_leconstr_env(env, sigma, c) +
      @lib.strbrk(" not in guarded form (should be a constructor,") +
      @lib.strbrk(" an abstraction, a match, a cofix or a recursive call)")
    ReturnPredicateNotCoInductive(c) =>
      @lib.str("The return clause of the following pattern matching should be") +
      @lib.strbrk(" a coinductive type:") +
      @lib.spc() +
      himsg_pr_leconstr_env(env, sigma, c)
  }
}

///|
/// (co)fixpoints
fn himsg_explain_ill_formed_rec_body(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  err : @kernel.GuardError,
  names : Array[@kernel.BinderAnnot],
  i : Int32,
  fixenv : @kernel.Env,
  vdefj : Array[@kernel.Judgment],
) -> @lib.Pp raise {
  let prt_name = (i : Int32) => {
    match names[i].name {
      Name(id) => @lib.str("Recursive definition of ") + @lib.str(id)
      Anonymous => @lib.str("The ") + @lib.pr_nth(i) + @lib.str(" definition")
    }
  }
  let st = match err {
    FixGuardError(err) =>
      himsg_explain_ill_formed_fix_body(env, sigma, names, i, err)
    CoFixGuardError(err) => himsg_explain_ill_formed_cofix_body(env, sigma, err)
  }
  let recdef = try {
    // May fail with unresolved globals.
    let fixenv = @engine.make_all_name_different(fixenv, sigma)
    let pvd = himsg_pr_leconstr_env(fixenv, sigma, vdefj[i].uj_val)
    @lib.str("Recursive definition is:") + @lib.spc() + pvd + @lib.str(".")
  } catch {
    e => if @lib.CErrors::noncritical(e) { @lib.mt() } else { raise e }
  }
  prt_name(i) +
  @lib.str(" is ill-formed.") +
  @lib.fnl() +
  @printing.pr_ne_context_of(@lib.str("In environment"), env, sigma) +
  st +
  @lib.str(".") +
  @lib.fnl() +
  recdef
}

///|
/// [explain_not_guarded env sigma cofix_err fix_errs recdef]: the error
/// raised by [Declare] when no combination of decreasing arguments makes a
/// (co)fixpoint guarded. [fix_errs] lists, for each tried combination
/// [nv] of decreasing arguments, the environment, the index of the
/// failing definition and the guard error.
pub fn explain_not_guarded(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cofix_err : (@kernel.Env, Int32, @kernel.CoFixGuardError)?,
  fix_errs : @list.List[
    (@kernel.Env, Int32, @list.List[Int32], @kernel.FixGuardError),
  ],
  recdef : @kernel.RecDecl,
) -> @lib.Pp raise {
  let names = recdef.names
  let defs = recdef.bodies
  let nfix = names.length()
  let lnames = @list.List(names.map(n => n.name))
  let prt_names = @lib.hov(
    0,
    @lib.str("Recursive definition of ") +
    @lib.pr_enum((na : @kernel.Name) => @lib.str(na.to_string()), lnames),
  )
  let st = match cofix_err {
    None => @lib.mt()
    Some((env, _, err)) =>
      (if nfix > 1 {
        @lib.str("As a mutual co-fixpoint:")
      } else {
        @lib.str("As a co-fixpoint:")
      }) +
      @lib.fnl() +
      himsg_explain_ill_formed_cofix_body(env, sigma, err)
  }
  let fix_word = if nfix > 1 {
    @lib.str("As a mutual fixpoint")
  } else {
    @lib.str("As a fixpoint")
  }
  let stl : Array[@lib.Pp] = []
  if fix_errs.iter().any(x => x.3 is RecursionOnIllegalTerm(_, _, _)) {
    for x in fix_errs {
      let (env, i, nv, err) = x
      let pairs = []
      for k, n in nv.to_array() {
        let na = match lnames.nth(k) {
          Some(na) => na
          None => abort("Himsg.explain_not_guarded: List.combine")
        }
        pairs.push((n, na))
      }
      if pairs.length() != lnames.length() {
        abort("Himsg.explain_not_guarded: List.combine")
      }
      stl.push(
        @lib.hov(
          0,
          fix_word +
          @lib.str(" decreasing on the ") +
          @lib.pr_enum(
            (p : (Int32, @kernel.Name)) => {
              @lib.pr_nth(p.0 + 1) +
              @lib.str(" argument of ") +
              @lib.str(p.1.to_string())
            },
            @list.List(pairs),
          ) +
          @lib.str(":"),
        ) +
        @lib.fnl() +
        himsg_explain_ill_formed_fix_body(env, sigma, names, i, err) +
        @lib.str(".") +
        @lib.fnl(),
      )
    }
  } else {
    match fix_errs {
      Empty => ()
      More((env, i, _, err), tail=_) =>
        // A common error independently on the decreasing argument
        stl.push(
          @lib.hov(0, fix_word + @lib.str(":")) +
          @lib.fnl() +
          himsg_explain_ill_formed_fix_body(env, sigma, names, i, err) +
          @lib.str(".") +
          @lib.fnl(),
        )
    }
  }
  let fixenv = env.push_rec_types(recdef)
  let st = @lib.prlist(x => x, @list.List([st] + stl))
  let pdefs = []
  for i, v in defs {
    let pp = try {
      // May fail with unresolved globals.
      let fixenv = @engine.make_all_name_different(fixenv, sigma)
      let pvd = himsg_pr_leconstr_env(fixenv, sigma, v)
      if nfix == 1 {
        @lib.str("Recursive definition is:") + @lib.spc() + pvd + @lib.str(".")
      } else {
        @lib.str("The ") +
        @lib.pr_nth(i + 1) +
        @lib.str(" recursive definition is:") +
        @lib.spc() +
        pvd +
        @lib.str(".")
      }
    } catch {
      e => if @lib.CErrors::noncritical(e) { @lib.mt() } else { raise e }
    }
    pdefs.push(pp)
  }
  prt_names +
  @lib.str(" is ill-formed.") +
  @lib.fnl() +
  @printing.pr_ne_context_of(@lib.str("In environment"), env, sigma) +
  st +
  @lib.prvecti_with_sep(@lib.fnl, (_, x) => x, pdefs)
}

///|
fn himsg_explain_ill_typed_rec_body(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  i : Int32,
  _names : Array[@kernel.BinderAnnot],
  vdefj : Array[@kernel.Judgment],
  vargs : Array[@kernel.Constr],
) -> @lib.Pp raise {
  let env = @engine.make_all_name_different(env, sigma)
  let pvd = himsg_pr_leconstr_env(env, sigma, vdefj[i].uj_val)
  let (pvdt, pv) = himsg_pr_explicit(env, sigma, vdefj[i].uj_type, vargs[i])
  @lib.str("The ") +
  (if vdefj.length() == 1 {
    @lib.mt()
  } else {
    @lib.pr_nth(i + 1) + @lib.spc()
  }) +
  @lib.str("recursive definition") +
  @lib.spc() +
  pvd +
  @lib.spc() +
  @lib.str("has type") +
  @lib.spc() +
  pvdt +
  @lib.spc() +
  @lib.str("while it should be") +
  @lib.spc() +
  pv +
  @lib.str(".")
}
