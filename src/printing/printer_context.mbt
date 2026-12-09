// Port of printing/printer.ml, second part: printers of declarations,
// contexts, goals, evars, transparent states, assumption sets and typing
// flags, and the [Debug] module.
//
// Deviations:
// * The getters of the options [Printing Compact Contexts], [Printing
//   Variables Status], [Hyps Limit] and [Printing All Assumptions] are
//   top-level [Getter]s; a failure to declare them aborts.
// * [Predicate.elements] is computed from the MoonBit [Pred] and sorted
//   with the order of the OCaml set ([Id.compare] = [String.compare],
//   [Constant.CanOrd.compare], [Projection.Repr.CanOrd.compare]), since the
//   derived MoonBit orders differ from the OCaml ones.
// * [axiom] / [context_object] are [Axiom] / [ContextObject];
//   [ContextObjectMap] is a [SortedMap] keyed by [ContextObject], whose
//   [Compare] (and [Eq]) is [OrderedContextObject.compare], with the user
//   orders of [Names] ported as [kername_compare] etc.
// * [theory_assumptions] is [TheoryAssumptions].
// * [Debug.goal_repr] / [Debug.pr_goal] are [debug_goal_repr] /
//   [debug_pr_goal].
// * [CList.chop] failing (a negative [Hyps Limit]) and [List.filter2] on
//   lists of different lengths abort, as the uncaught OCaml exceptions.
// * Where OCaml evaluates the operands of [++] right to left and both
//   operands may have side effects (warnings of reversible printing),
//   the right operand is computed first.

///|
let get_compact_context : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Printing", "Compact", "Contexts"],
  value=false,
) catch {
  e =>
    abort(
      "Printer: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
let print_var_status : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Printing", "Variables", "Status"],
  value=false,
) catch {
  e =>
    abort(
      "Printer: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// The number of printed hypothesis in a goal. If [None], no limit.
let print_hyps_limit : @library.Getter[Int?] = @library.declare_intopt_option_and_ref(
  key=["Hyps", "Limit"],
  value=None,
) catch {
  e =>
    abort(
      "Printer: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
let print_all_assumptions : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Printing", "All", "Assumptions"],
  value=false,
) catch {
  e =>
    abort(
      "Printer: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
fn is_cast_constr(c : @kernel.Constr) -> Bool {
  match c.kind() {
    KCast(_, _, _) => true
    _ => false
  }
}

// Contexts and declarations ------------------------------------------------

///|
pub fn pr_ecompacted_decl(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  decl : CompactedDecl,
) -> @lib.Pp raise {
  let (ids, pbody, typ) = match decl {
    LocalAssum(ids, typ) => (ids, None, typ)
    LocalDef(ids, c, typ) => {
      // Force evaluation
      let pb = pr_leconstr_env(inctx=true, flags?, env, sigma, c)
      let pb = if @engine.is_cast(sigma, c) { @lib.surround(pb) } else { pb }
      (ids, Some(pb), typ)
    }
  }
  let pp_status = (status : @kernel.VarStatus?) => if (print_var_status.get)() {
    match status {
      None => @lib.mt()
      Some(SecVar) =>
        @lib.spc() + pr_in_comment(@lib.str("section variable"))
      Some(ProofVar) => @lib.spc() + pr_in_comment(@lib.str("hypothesis"))
    }
  } else {
    @lib.mt()
  }
  let pids = @lib.hov(
    0,
    prlist_with_sep_r(
      () => @lib.pr_comma(),
      (x : (@kernel.VarStatus?, (String, @kernel.Relevance))) => {
        let (status, (id, _)) = x
        pr_id(id) + pp_status(status)
      },
      ids,
    ),
  )
  let pt = pr_letype_env(flags?, env, sigma, typ)
  match pbody {
    None => @lib.hov(2, pids + @lib.str(" :") + @lib.spc() + pt)
    Some(pbody) =>
      @lib.hov(
        2,
        pids +
        @lib.str(" :=") +
        @lib.spc() +
        pbody +
        @lib.spc() +
        @lib.str(": ") +
        pt,
      )
  }
}

///|
pub fn pr_enamed_decl(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  status : @kernel.VarStatus?,
  decl : @kernel.NamedDecl,
) -> @lib.Pp raise {
  pr_ecompacted_decl(
    flags?,
    env,
    sigma,
    CompactedDecl::of_named_decl(status, decl),
  )
}

///|
pub fn pr_named_decl(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  status : @kernel.VarStatus?,
  decl : @kernel.NamedDecl,
) -> @lib.Pp raise {
  pr_enamed_decl(flags?, env, sigma, status, decl)
}

///|
pub fn pr_rel_decl(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  decl : @kernel.RelDecl,
) -> @lib.Pp raise {
  let na = decl.name()
  let typ = decl.get_type()
  let pbody = match decl {
    LocalAssum(_, _) => @lib.mt()
    LocalDef(_, c, _) => {
      // Force evaluation
      let pb = pr_lconstr_env(inctx=true, flags?, env, sigma, c)
      let pb = if is_cast_constr(c) { @lib.surround(pb) } else { pb }
      @lib.str(":=") + @lib.spc() + pb + @lib.spc()
    }
  }
  let ptyp = pr_ltype_env(flags?, env, sigma, typ)
  match na {
    Anonymous =>
      @lib.hov(
        2,
        @lib.str("<>") +
        @lib.spc() +
        pbody +
        @lib.str(":") +
        @lib.spc() +
        ptyp,
      )
    Name(id) =>
      @lib.hov(
        2,
        pr_id(id) + @lib.spc() + pbody + @lib.str(":") + @lib.spc() + ptyp,
      )
  }
}

///|
pub fn pr_erel_decl(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  decl : @kernel.RelDecl,
) -> @lib.Pp raise {
  pr_rel_decl(flags?, env, sigma, decl)
}

// Prints out an "env" in a nice format. We print out the signature, then a
// horizontal bar, then the debruijn environment. It's printed out from
// outermost to innermost, so it's readable.

///|
/// Prints a signature, all declarations on the same line if possible.
pub fn pr_named_context(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @list.List[@kernel.NamedDecl],
) -> @lib.Pp raise {
  @lib.hv(
    0,
    prlist_with_sep_r(
      () => @lib.ws(2),
      d => pr_named_decl(flags?, env, sigma, None, d),
      ctx,
    ),
  )
}

///|
pub fn pr_named_context_of(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  let psl = env
    .fold_named_context(
      (env, status, d, pps : @list.List[@lib.Pp]) => pps.prepend(
        pr_named_decl(flags?, env, sigma, Some(status), d),
      ),
      init=@list.List([]),
    )
    .rev()
  @lib.hv(0, @lib.prlist_with_sep(() => @lib.ws(2), x => x, psl))
}

///|
pub fn pr_var_list_decl(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  decl : CompactedDecl,
) -> @lib.Pp raise {
  @lib.hov(0, pr_ecompacted_decl(flags?, env, sigma, decl))
}

///|
pub fn pr_rel_context(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rel_context : @kernel.RelContext,
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let ppflags = of_printing_flags(flags)
  pr_binders(
    flags=ppflags,
    env,
    sigma,
    @interp.extern_rel_context(flags~, env, sigma, rel_context),
  )
}

///|
pub fn pr_rel_context_of(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  pr_rel_context(flags?, env, sigma, env.rel_context())
}

///|
/// Prints an env (variables and de Bruijn). Separator: newline.
pub fn pr_context_unlimited(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  // [List.fold_right] over the compacted context (most recent first): the
  // oldest declaration is printed first.
  let compacted = compact_named_context(sigma, env.named_context_val()).to_array()
  let mut sign_env = @lib.mt()
  for i = compacted.length() - 1; i >= 0; i = i - 1 {
    let pidt = pr_ecompacted_decl(flags?, env, sigma, compacted[i])
    sign_env = sign_env + @lib.fnl() + pidt
  }
  let db_env = env.fold_rel_context(
    (env, d, pps) => {
      let pnat = pr_rel_decl(flags?, env, sigma, d)
      pps + @lib.fnl() + pnat
    },
    init=@lib.mt(),
  )
  sign_env + db_env
}

///|
pub fn pr_ne_context_of(
  header : @lib.Pp,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  if env.rel_context().length() == 0 && env.named_context().is_empty() {
    @lib.mt()
  } else {
    let penv = pr_context_unlimited(flags?, env, sigma)
    header + penv + @lib.fnl()
  }
}

///|
/// Heuristic for horizontalizing hypothesis that the user probably
/// considers as "variables": An hypothesis H:T where T:S and S<>Prop.
fn should_compact(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
) -> Bool raise {
  (get_compact_context.get)() &&
  {
    let type_of_typ = @pretyping.get_type_of(env, sigma, typ)
    !@engine.is_Prop(sigma, type_of_typ)
  }
}

///|
/// If option Compact Contexts is set, we pack "simple" hypothesis in a hov
/// box (with three sapaces as a separator), the global box being a v box.
fn bld_sign_env(
  flags : @pretyping.PrintingFlags?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctxt : @list.List[CompactedDecl],
  pps : @lib.Pp,
) -> @lib.Pp raise {
  match ctxt {
    Empty => pps
    More(d, tail=ctxt_) => {
      let compact = match d {
        LocalAssum(_, typ) => should_compact(env, sigma, typ)
        _ => false
      }
      if compact {
        let (pps_, ctxt_) = bld_sign_env_id(
          flags,
          env,
          sigma,
          ctxt,
          @lib.mt(),
          true,
        )
        // putting simple hyps in a more horizontal flavor
        bld_sign_env(
          flags,
          env,
          sigma,
          ctxt_,
          pps + @lib.brk(0, 0) + @lib.hov(0, pps_),
        )
      } else {
        let pidt = pr_var_list_decl(flags?, env, sigma, d)
        let pps_ = pps + @lib.brk(0, 0) + pidt
        bld_sign_env(flags, env, sigma, ctxt_, pps_)
      }
    }
  }
}

///|
fn bld_sign_env_id(
  flags : @pretyping.PrintingFlags?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctxt : @list.List[CompactedDecl],
  pps : @lib.Pp,
  is_start : Bool,
) -> (@lib.Pp, @list.List[CompactedDecl]) raise {
  match ctxt {
    Empty => (pps, ctxt)
    More(LocalAssum(_, typ) as d, tail=ctxt_) =>
      if should_compact(env, sigma, typ) {
        let pidt = pr_var_list_decl(flags?, env, sigma, d)
        let pps_ = pps +
          (if !is_start { @lib.brk(3, 0) } else { @lib.mt() }) +
          pidt
        bld_sign_env_id(flags, env, sigma, ctxt_, pps_, false)
      } else {
        (pps, ctxt)
      }
    _ => (pps, ctxt)
  }
}

///|
/// [CList.chop]
fn[A] list_chop(
  n : Int,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) {
  let acc = []
  let mut l = l
  let mut i = n
  while i != 0 {
    match l {
      More(h, tail=t) => {
        acc.push(h)
        l = t
        i = i - 1
      }
      Empty => abort("Failure: List.chop")
    }
  }
  (@list.List(acc), l)
}

///|
/// Compact printing an env (variables and de Bruijn). Separator: three
/// spaces between simple hyps, and newline otherwise.
pub fn pr_context_limit_compact(
  n? : Int,
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  let ctxt = env.named_context_val()
  let ctxt = compact_named_context(sigma, ctxt)
  let lgth = ctxt.length()
  let n_capped = match n {
    None => lgth
    Some(n) if n > lgth => lgth
    Some(n) => n
  }
  let (ctxt_chopped, ctxt_hidden) = list_chop(n_capped, ctxt)
  // a dot line hinting the number of hidden hyps.
  let hidden_dots = String::make(ctxt_hidden.length(), '.')
  let sign_env = @lib.v(
    0,
    @lib.str(hidden_dots) +
    @lib.mt() +
    bld_sign_env(flags, env, sigma, ctxt_chopped.rev(), @lib.mt()),
  )
  let db_env = env.fold_rel_context(
    (env, d, pps) => pps + @lib.fnl() + pr_rel_decl(flags?, env, sigma, d),
    init=@lib.mt(),
  )
  sign_env + db_env
}

///|
pub fn pr_context_of(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  let n = (print_hyps_limit.get)()
  @lib.hv(0, pr_context_limit_compact(n?, flags?, env, sigma))
}

// Display goal parts (Proof mode) --------------------------------------------

///|
pub fn[A] pr_predicate(
  pr_elt : (A) -> @lib.Pp raise?,
  p : (Bool, @list.List[A]),
) -> @lib.Pp raise? {
  let (b, elts) = p
  let pr_elts = prlist_with_sep_r(() => @lib.spc(), pr_elt, elts)
  if b {
    @lib.str("all") +
    (if elts.is_empty() {
      @lib.mt()
    } else {
      @lib.str(" except: ") + pr_elts
    })
  } else if elts.is_empty() {
    @lib.str("none")
  } else {
    pr_elts
  }
}

///|
/// [Predicate.elements], the elements sorted by [cmp].
fn[A] pred_elements(
  cmp : (A, A) -> Int,
  p : @kernel.Pred[A],
) -> (Bool, @list.List[A]) {
  let (b, s) = match p {
    Finite(s) => (false, s)
    Cofinite(s) => (true, s)
  }
  let elts = s.to_array()
  elts.sort_by(cmp)
  (b, @list.List(elts))
}

///|
/// [DirPath.compare]: [List.compare Id.compare] on the OCaml
/// representation (innermost identifier first).
fn dirpath_compare(d1 : @kernel.DirPath, d2 : @kernel.DirPath) -> Int {
  let n1 = d1.ids.length()
  let n2 = d2.ids.length()
  let mut i = 0
  while true {
    if i == n1 && i == n2 {
      return 0
    }
    if i == n1 {
      return -1
    }
    if i == n2 {
      return 1
    }
    let c = @clib.CString::compare(d1.ids[n1 - 1 - i], d2.ids[n2 - 1 - i])
    if c != 0 {
      return c
    }
    i = i + 1
  }
  0
}

///|
/// [ModPath.compare]
fn modpath_compare(mp1 : @kernel.ModPath, mp2 : @kernel.ModPath) -> Int {
  match (mp1, mp2) {
    (MPfile(p1), MPfile(p2)) => dirpath_compare(p1, p2)
    (MPbound(id1), MPbound(id2)) => {
      let c = id1.uid.compare(id2.uid)
      if c != 0 {
        return c
      }
      let c = @clib.CString::compare(id1.id, id2.id)
      if c != 0 {
        return c
      }
      dirpath_compare(id1.dp, id2.dp)
    }
    (MPdot(mp1, l1), MPdot(mp2, l2)) => {
      let c = @clib.CString::compare(l1, l2)
      if c != 0 {
        c
      } else {
        modpath_compare(mp1, mp2)
      }
    }
    (MPfile(_), _) => -1
    (MPbound(_), MPfile(_)) => 1
    (MPbound(_), MPdot(_, _)) => -1
    (MPdot(_, _), _) => 1
  }
}

///|
/// [KerName.compare] (hence [Constant.UserOrd.compare],
/// [Constant.CanOrd.compare] and the [MutInd] ones, kernel pairs being
/// single kernel names in the MoonBit kernel).
fn kername_compare(kn1 : @kernel.KerName, kn2 : @kernel.KerName) -> Int {
  let c = @clib.CString::compare(kn1.label, kn2.label)
  if c != 0 {
    c
  } else {
    modpath_compare(kn1.modpath, kn2.modpath)
  }
}

///|
/// [Ind.UserOrd.compare] / [Ind.CanOrd.compare]
fn ind_compare(i1 : @kernel.Inductive, i2 : @kernel.Inductive) -> Int {
  let c = i1.idx.compare(i2.idx)
  if c == 0 {
    kername_compare(i1.mind, i2.mind)
  } else {
    c
  }
}

///|
/// [Construct.UserOrd.compare]
fn constructor_compare(
  c1 : @kernel.Constructor,
  c2 : @kernel.Constructor,
) -> Int {
  let c = c1.idx.compare(c2.idx)
  if c == 0 {
    ind_compare(c1.ind, c2.ind)
  } else {
    c
  }
}

///|
/// [GlobRef.UserOrd.compare]
fn globref_compare(x : @kernel.GlobRef, y : @kernel.GlobRef) -> Int {
  match (x, y) {
    (VarRef(v1), VarRef(v2)) => @clib.CString::compare(v1, v2)
    (VarRef(_), _) => -1
    (_, VarRef(_)) => 1
    (ConstRef(cx), ConstRef(cy)) => kername_compare(cx, cy)
    (ConstRef(_), _) => -1
    (_, ConstRef(_)) => 1
    (IndRef(ix), IndRef(iy)) => ind_compare(ix, iy)
    (IndRef(_), _) => -1
    (_, IndRef(_)) => 1
    (ConstructRef(cx), ConstructRef(cy)) => constructor_compare(cx, cy)
  }
}

///|
/// [Projection.Repr.CanOrd.compare]
fn proj_repr_compare(a : @kernel.ProjRepr, b : @kernel.ProjRepr) -> Int {
  let c = ind_compare(a.ind, b.ind)
  if c != 0 {
    return c
  }
  let c = a.arg.compare(b.arg)
  if c != 0 {
    c
  } else {
    a.npars.compare(b.npars)
  }
}

///|
/// [Projection.Repr.print]
fn pr_proj_repr(p : @kernel.ProjRepr) -> @lib.Pp {
  @lib.str(p.ind.mind.to_string()) +
  @lib.str(".") +
  @lib.int(p.ind.idx) +
  @lib.str(".") +
  @lib.surround(@lib.int(p.arg))
}

///|
pub fn pr_cpred(p : @kernel.Pred[@kernel.KerName]) -> @lib.Pp raise {
  let env = @library.Global::env()
  let safe_pr_constant = (kn : @kernel.KerName) => pr_constant(env, kn) catch {
    @library.NotFound =>
      if @lib.in_debugger.val || @lib.in_ml_toplevel.val {
        @lib.str(kn.to_string())
      } else {
        raise @library.NotFound
      }
  }
  pr_predicate(safe_pr_constant, pred_elements(kername_compare, p))
}

///|
pub fn pr_idpred(p : @kernel.Pred[String]) -> @lib.Pp {
  pr_predicate(@lib.str, pred_elements(@clib.CString::compare, p))
}

///|
pub fn pr_prpred(p : @kernel.Pred[@kernel.ProjRepr]) -> @lib.Pp {
  pr_predicate(pr_proj_repr, pred_elements(proj_repr_compare, p))
}

///|
pub fn pr_transparent_state(ts : @kernel.TransparentState) -> @lib.Pp raise {
  // Right-to-left evaluation of the operands of [++].
  let pprj = pr_prpred(ts.tr_prj)
  let pcst = pr_cpred(ts.tr_cst)
  let pvar = pr_idpred(ts.tr_var)
  @lib.hv(
    0,
    @lib.str("VARIABLES: ") +
    pvar +
    @lib.fnl() +
    @lib.str("CONSTANTS: ") +
    pcst +
    @lib.fnl() +
    @lib.str("PROJECTIONS: ") +
    pprj +
    @lib.fnl(),
  )
}

///|
/// [List.filter2 (fun b _ -> not b) f ctx], second component.
fn filtered_out_decls(
  f : Array[Bool],
  ctx : @list.List[@kernel.NamedDecl],
) -> @list.List[@kernel.NamedDecl] {
  if f.length() != ctx.length() {
    abort("Invalid_argument: List.filter2")
  }
  let res = []
  for i, d in ctx {
    if !f[i] {
      res.push(d)
    }
  }
  @list.List(res)
}

///|
/// Display evar type: a context and a type.
pub fn pr_evgl_sign(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  evi : @engine.EvarInfo,
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let env = @engine.evar_env(env, evi)
  let ps = pr_named_context_of(flags~, env, sigma)
  let l = match @engine.evar_filter(evi).repr() {
    None => @list.List([])
    Some(f) => filtered_out_decls(f, @engine.evar_context(evi))
  }
  let ids = l.rev_map(d => d.id())
  let warn = if ids.is_empty() {
    @lib.mt()
  } else {
    @lib.str(" (") +
    @lib.prlist_with_sep(@lib.pr_comma, pr_id, ids) +
    @lib.str(" cannot be used)")
  }
  let concl = @engine.evar_concl(evi)
  let pc = pr_leconstr_env(flags~, env, sigma, concl)
  let candidates = match @engine.evar_candidates(evi) {
    None => @lib.mt()
    Some(l) =>
      @lib.spc() +
      @lib.str("= {") +
      prlist_with_sep_r(
        () => @lib.str("|"),
        c => pr_leconstr_env(flags~, env, sigma, c),
        @list.List(l),
      ) +
      @lib.str("}")
  }
  @lib.hov(
    0,
    @lib.str("[") +
    ps +
    @lib.spc() +
    @lib.str("|- ") +
    pc +
    @lib.str("]") +
    candidates +
    warn,
  )
}

///|
/// Print an existential variable.
pub fn pr_evar(
  flags? : @pretyping.PrintingFlags,
  sigma : @engine.EvarMap,
  ev : (Int, @engine.EvarInfo),
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let (evk, evi) = ev
  let env = @library.Global::env()
  let pegl = pr_evgl_sign(flags~, env, sigma, evi)
  @lib.hov(
    2,
    pr_existential_key(env, sigma, evk) + @lib.str(" :") + @lib.spc() + pegl,
  )
}

///|
/// Print an enumerated list of existential variables. The rest of the list
/// is printed before its head, as OCaml evaluates the operands of [++]
/// right to left.
fn pr_evars_int_hd(
  pr : (Int, Int, @engine.EvarInfo) -> @lib.Pp raise,
  sigma : @engine.EvarMap,
  i : Int,
  l : @list.List[(Int, @engine.EvarInfo)],
) -> @lib.Pp raise {
  match l {
    Empty => @lib.mt()
    More((evk, evi), tail=rest) => {
      let prest = match rest {
        Empty => @lib.mt()
        _ => @lib.fnl() + pr_evars_int_hd(pr, sigma, i + 1, rest)
      }
      @lib.hov(0, pr(i, evk, evi)) + prest
    }
  }
}

///|
pub fn pr_evars_int(
  flags? : @pretyping.PrintingFlags,
  sigma : @engine.EvarMap,
  shelf~ : @list.List[Int],
  given_up~ : @list.List[Int],
  i : Int,
  evs : @sorted_map.SortedMap[Int, @engine.EvarInfo],
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let pr_status = (i : Int) => {
    let status = if shelf.contains(i) {
      @list.List([@lib.str("shelved")])
    } else if given_up.contains(i) {
      @list.List([@lib.str("given up")])
    } else {
      @list.List([])
    }
    // Check whether the evar has an unfocusable name
    let status = if !sigma.evar_has_unambiguous_name(i) {
      status.prepend(@lib.str("only printing"))
    } else {
      status
    }
    match status {
      Empty => @lib.mt()
      More(s, tail=Empty) => @lib.str(" (") + s + @lib.str(")")
      More(s1, tail=More(s2, tail=_)) =>
        @lib.str(" (") + s2 + @lib.str("; ") + s1 + @lib.str(")")
    }
  }
  pr_evars_int_hd(
    (i, evk, evi) => {
      let pst = pr_status(evk)
      let pev = pr_evar(flags~, sigma, (evk, evi))
      @lib.str("Existential ") +
      @lib.int(i) +
      @lib.str(" =") +
      @lib.spc() +
      pev +
      pst
    },
    sigma,
    i,
    @list.List(evs.to_array()),
  )
}

///|
pub fn pr_evars(
  flags? : @pretyping.PrintingFlags,
  sigma : @engine.EvarMap,
  evs : @sorted_map.SortedMap[Int, @engine.EvarInfo],
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  pr_evars_int_hd(
    (_i, evk, evi) => pr_evar(flags~, sigma, (evk, evi)),
    sigma,
    1,
    @list.List(evs.to_array()),
  )
}

///|
/// Display a list of evars given by their name, with a prefix.
pub fn pr_ne_evar_set(
  flags? : @pretyping.PrintingFlags,
  hd : @lib.Pp,
  tl : @lib.Pp,
  sigma : @engine.EvarMap,
  l : @sorted_set.SortedSet[Int],
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  if !l.is_empty() {
    let mut m : @sorted_map.SortedMap[Int, @engine.EvarInfo] = @sorted_map.SortedMap::empty()
    for ev in l {
      let evi = sigma.find_undefined(ev)
      m = m.insert(ev, @engine.nf_evar_info(sigma, evi))
    }
    hd + pr_evars(flags~, sigma, m) + tl
  } else {
    @lib.mt()
  }
}

// Printer function for sets of Assumptions.assumptions. It is used
// primarily by the Print Assumptions command.

///|
/// [axiom]
#derive(Debug)
pub(all) enum Axiom {
  Constant(@kernel.KerName)
  Positive(@kernel.KerName)
  Guarded(@kernel.GlobRef)
  TypeInType(@kernel.GlobRef)
  UncheckedEliminations(@kernel.GlobRef)
  UIP(@kernel.KerName)
  IndicesNotMattering(@kernel.KerName)
  ImpredicativeSet(@kernel.GlobRef)
  UncheckedOpaque(@kernel.KerName)
}

///|
/// [context_object]
#derive(Debug)
pub(all) enum ContextObject {
  /// A section variable or a Let definition
  Variable(String)
  Axiom(Axiom, @list.List[(@kernel.GlobRef, @kernel.RelContext, @kernel.Constr)])
  /// An opaque constant.
  Opaque(@kernel.KerName)
  /// An opaque constant whose body could not be accessed.
  UnreachableOpaque(@kernel.KerName)
  Transparent(@kernel.KerName)
}

///|
/// [OrderedContextObject.compare_axiom]
fn compare_axiom(x : Axiom, y : Axiom) -> Int {
  match (x, y) {
    (Constant(k1), Constant(k2)) | (UncheckedOpaque(k1), UncheckedOpaque(k2)) =>
      kername_compare(k1, k2)
    (Positive(m1), Positive(m2))
    | (UIP(m1), UIP(m2))
    | (IndicesNotMattering(m1), IndicesNotMattering(m2)) =>
      kername_compare(m1, m2)
    (Guarded(k1), Guarded(k2))
    | (TypeInType(k1), TypeInType(k2))
    | (UncheckedEliminations(k1), UncheckedEliminations(k2))
    | (ImpredicativeSet(k1), ImpredicativeSet(k2)) => globref_compare(k1, k2)
    (UncheckedOpaque(_), _) => -1
    (_, UncheckedOpaque(_)) => 1
    (Constant(_), _) => -1
    (_, Constant(_)) => 1
    (Positive(_), _) => -1
    (_, Positive(_)) => 1
    (Guarded(_), _) => -1
    (_, Guarded(_)) => 1
    (TypeInType(_), _) => -1
    (_, TypeInType(_)) => 1
    (UncheckedEliminations(_), _) => -1
    (_, UncheckedEliminations(_)) => 1
    (UIP(_), _) => -1
    (_, UIP(_)) => 1
    (IndicesNotMattering(_), _) => -1
    (_, IndicesNotMattering(_)) => 1
  }
}

///|
/// [OrderedContextObject.compare]
fn compare_context_object(x : ContextObject, y : ContextObject) -> Int {
  match (x, y) {
    (Variable(i1), Variable(i2)) => @clib.CString::compare(i1, i2)
    (Variable(_), _) => -1
    (_, Variable(_)) => 1
    (Axiom(k1, _), Axiom(k2, _)) => compare_axiom(k1, k2)
    (Axiom(_, _), _) => -1
    (_, Axiom(_, _)) => 1
    (Opaque(k1), Opaque(k2)) => kername_compare(k1, k2)
    (Opaque(_), _) => -1
    (_, Opaque(_)) => 1
    (UnreachableOpaque(k1), UnreachableOpaque(k2)) => kername_compare(k1, k2)
    (UnreachableOpaque(_), _) => -1
    (_, UnreachableOpaque(_)) => 1
    (Transparent(k1), Transparent(k2)) => kername_compare(k1, k2)
  }
}

///|
pub impl Eq for ContextObject with equal(self, other) {
  compare_context_object(self, other) == 0
}

///|
pub impl Compare for ContextObject with compare(self, other) {
  compare_context_object(self, other)
}

///|
/// [theory_assumptions]
pub(all) struct TheoryAssumptions {
  has_impredicative_set : Bool
  has_rewrite_rules : Bool
  has_type_in_type : Bool
  has_unchecked_eliminations : Bool
}

///|
pub fn pr_assumptionset(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  theory_info : TheoryAssumptions,
  s : @sorted_map.SortedMap[ContextObject, @kernel.Constr],
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let print_all = (print_all_assumptions.get)()
  let dominated_by_env = (ax : Axiom) => !print_all &&
    (match ax {
      IndicesNotMattering(_) => !env.indices_matter()
      ImpredicativeSet(_) => !env.is_impredicative_set()
      _ => false
    })
  let s = s.filter((k, _v) => match k {
    Axiom(ax, _) => !dominated_by_env(ax)
    _ => true
  })
  let show_theory_impredicative_set = (print_all &&
    theory_info.has_impredicative_set) ||
    env.is_impredicative_set()
  let show_theory_rewrite_rules = (print_all && theory_info.has_rewrite_rules) ||
    env.rewrite_rules_allowed
  let show_theory_type_in_type = (print_all && theory_info.has_type_in_type) ||
    env.type_in_type()
  let show_theory_unchecked_eliminations = (print_all &&
    theory_info.has_unchecked_eliminations) ||
    env.ignore_elim_constraints()
  if s.is_empty() &&
    !show_theory_rewrite_rules &&
    !show_theory_impredicative_set {
    return @lib.str("Closed under the global context")
  }
  let safe_pr_constant = (env : @kernel.Env, kn : @kernel.KerName) => pr_constant(
    env, kn,
  ) catch {
    @library.NotFound => @lib.str(kn.to_string())
  }
  let safe_pr_global = (env : @kernel.Env, gr : @kernel.GlobRef) => @engine.pr_global_env(
    env, gr,
  ) catch {
    @library.NotFound =>
      match gr {
        VarRef(id) => @lib.str(id)
        ConstRef(con) => @lib.str(con.to_string())
        IndRef({ mind, .. }) => @lib.str(mind.to_string())
        ConstructRef(_) =>
          abort("Assert_failure: Printer.pr_assumptionset.safe_pr_global")
      }
  }
  let safe_pr_inductive = (env : @kernel.Env, kn : @kernel.KerName) => pr_inductive(
    env,
    { mind: kn, idx: 0 },
  ) catch {
    @library.NotFound => @lib.str(kn.to_string())
  }
  let safe_pr_ltype = (env : @kernel.Env, sigma, typ) => {
    let pt = pr_ltype_env(flags~, env, sigma, typ)
    @lib.str(" :") + @lib.spc() + pt
  } catch {
    e => if @lib.CErrors::noncritical(e) { @lib.mt() } else { raise e }
  }
  let safe_pr_ltype_relctx = (rctx : @kernel.RelContext, typ) => {
    let env = env.push_rel_context(rctx)
    {
      let pt = pr_ltype_env(flags~, env, sigma, typ)
      @lib.str(" ") + pt
    } catch {
      e => if @lib.CErrors::noncritical(e) { @lib.mt() } else { raise e }
    }
  }
  let pr_axiom = (env : @kernel.Env, ax : Axiom, typ : @kernel.Constr) => match
    ax {
    Constant(kn) => {
      let pt = safe_pr_ltype(env, sigma, typ)
      @lib.hov(2, safe_pr_constant(env, kn) + pt)
    }
    Positive(m) =>
      @lib.hov(
        2,
        safe_pr_inductive(env, m) +
        @lib.spc() +
        @lib.strbrk("is assumed to be positive."),
      )
    Guarded(gr) =>
      @lib.hov(
        2,
        safe_pr_global(env, gr) +
        @lib.spc() +
        @lib.strbrk("is assumed to be guarded."),
      )
    TypeInType(gr) =>
      @lib.hov(
        2,
        safe_pr_global(env, gr) +
        @lib.spc() +
        @lib.strbrk("relies on an unsafe hierarchy."),
      )
    UncheckedEliminations(gr) =>
      @lib.hov(
        2,
        safe_pr_global(env, gr) +
        @lib.spc() +
        @lib.strbrk("relies on unchecked sort eliminations."),
      )
    UIP(mind) =>
      @lib.hov(
        2,
        safe_pr_inductive(env, mind) +
        @lib.spc() +
        @lib.strbrk("relies on definitional UIP."),
      )
    IndicesNotMattering(mind) =>
      @lib.hov(
        2,
        safe_pr_inductive(env, mind) +
        @lib.spc() +
        @lib.strbrk("relies on indices not mattering."),
      )
    ImpredicativeSet(gr) =>
      @lib.hov(
        2,
        safe_pr_global(env, gr) +
        @lib.spc() +
        @lib.strbrk("was typed with Set being impredicative."),
      )
    UncheckedOpaque(kn) =>
      @lib.hov(
        2,
        safe_pr_constant(env, kn) +
        @lib.spc() +
        @lib.strbrk("has an opaque proof not checked by the kernel."),
      )
  }
  // [ContextObjectMap.fold]: increasing keys, each section list ends up in
  // decreasing order.
  let mut vars : @list.List[@lib.Pp] = @list.List([])
  let mut axioms : @list.List[@lib.Pp] = @list.List([])
  let mut opaques : @list.List[@lib.Pp] = @list.List([])
  let mut unreachables : @list.List[@lib.Pp] = @list.List([])
  let mut trans : @list.List[@lib.Pp] = @list.List([])
  for t, typ in s {
    match t {
      Variable(id) => {
        let pt = pr_ltype_env(flags~, env, sigma, typ)
        let pvar = pr_id(id) + @lib.spc() + @lib.str(": ") + pt
        vars = vars.prepend(pvar)
      }
      Axiom(axiom, Empty) => {
        let ax = pr_axiom(env, axiom, typ)
        axioms = axioms.prepend(ax)
      }
      Axiom(axiom, l) => {
        let used = prlist_with_sep_r(
          () => @lib.cut(),
          (x : (@kernel.GlobRef, @kernel.RelContext, @kernel.Constr)) => {
            let (gr, ctx, ty) = x
            let lab = match gr {
              ConstRef(kn) => kn.label
              IndRef({ mind: kn, .. })
              | ConstructRef({ ind: { mind: kn, .. }, .. }) => kn.label
              VarRef(id) => id
            }
            let pt = safe_pr_ltype_relctx(ctx, ty)
            @lib.str("used in ") +
            @lib.str(lab) +
            @lib.str(" to prove") +
            @lib.fnl() +
            pt
          },
          l,
        )
        let ax = pr_axiom(env, axiom, typ) + @lib.spc() + used
        axioms = axioms.prepend(ax)
      }
      Opaque(kn) => {
        let pt = safe_pr_ltype(env, sigma, typ)
        let opq = safe_pr_constant(env, kn) + pt
        opaques = opaques.prepend(opq)
      }
      UnreachableOpaque(kn) => {
        let pt = safe_pr_ltype(env, sigma, typ)
        let unr = @lib.hov(2, safe_pr_constant(env, kn) + pt)
        unreachables = unreachables.prepend(unr)
      }
      Transparent(kn) => {
        let pt = safe_pr_ltype(env, sigma, typ)
        let tran = safe_pr_constant(env, kn) + pt
        trans = trans.prepend(tran)
      }
    }
  }
  let mut theory : @list.List[@lib.Pp] = if show_theory_impredicative_set {
    @list.List([@lib.str("Set is impredicative")])
  } else {
    @list.List([])
  }
  if show_theory_rewrite_rules {
    theory = theory.prepend(
      @lib.str("Rewrite rules are allowed (subject reduction might be broken)"),
    )
  }
  if show_theory_type_in_type {
    theory = theory.prepend(
      @lib.str("Type hierarchy is collapsed (logic is inconsistent)"),
    )
  }
  if show_theory_unchecked_eliminations {
    theory = theory.prepend(
      @lib.str(
        "Sort elimination constraints are not checked (logic is inconsistent)",
      ),
    )
  }
  let opt_list = (title : @lib.Pp, l : @list.List[@lib.Pp]) => match l {
    Empty => None
    l =>
      Some(
        title +
        @lib.fnl() +
        @lib.v(0, @lib.prlist_with_sep(@lib.fnl, x => x, l)),
      )
  }
  let assums = [
    opt_list(@lib.str("Transparent constants:"), trans),
    opt_list(@lib.str("Section Variables:"), vars),
    opt_list(@lib.str("Axioms:"), axioms),
    opt_list(@lib.str("Opaque proofs that could not be accessed:"), unreachables),
    opt_list(@lib.str("Opaque constants:"), opaques),
    opt_list(@lib.str("Theory:"), theory),
  ]
  let present = []
  for a in assums {
    if a is Some(pp) {
      present.push(pp)
    }
  }
  @lib.prlist_with_sep(@lib.fnl, x => x, @list.List(present))
}

///|
pub fn pr_typing_flags(flags : @kernel.TypingFlags) -> @lib.Pp {
  @lib.str("check_guarded: ") +
  @lib.bool(flags.check_guarded) +
  @lib.fnl() +
  @lib.str("check_positive: ") +
  @lib.bool(flags.check_positive) +
  @lib.fnl() +
  @lib.str("check_universes: ") +
  @lib.bool(flags.check_universes) +
  @lib.fnl() +
  // shown only when disabled: this flag has no vernacular setter and should
  // stay obscure (see #22294 discussion)
  (if flags.check_eliminations {
    @lib.mt()
  } else {
    @lib.str("check_eliminations: ") +
    @lib.bool(flags.check_eliminations) +
    @lib.fnl()
  }) +
  @lib.str("definitional uip: ") +
  @lib.bool(flags.allow_uip)
}

// Debug ----------------------------------------------------------------------

///|
/// [Debug.goal_repr]
pub fn debug_goal_repr(
  sigma : @engine.EvarMap,
  g : Int,
) -> (@kernel.Env, @kernel.Constr) raise {
  let evi = sigma.find(g)
  let env = @engine.evar_filtered_env(@library.Global::env(), evi)
  let concl = match @engine.evar_body(evi) {
    EvarEmpty => @engine.evar_concl(evi)
    EvarDefined(b) => @pretyping.get_type_of(env, sigma, b)
  }
  (env, concl)
}

///|
/// [Debug.pr_goal]
pub fn debug_pr_goal(
  flags? : @pretyping.PrintingFlags,
  gl : @engine.Goal,
) -> @lib.Pp raise {
  let flags = combined_or_current(flags)
  let sigma = gl.sigma()
  let g = gl.goal()
  let (env, concl) = debug_goal_repr(sigma, g)
  let pconcl = pr_letype_env(goal_concl_style=true, flags~, env, sigma, concl)
  let pctx = pr_context_of(flags~, env, sigma)
  let goal = pctx +
    @lib.cut() +
    @lib.str("============================") +
    @lib.cut() +
    @lib.hov(0, pconcl)
  @lib.str("  ") + @lib.v(0, goal)
}
