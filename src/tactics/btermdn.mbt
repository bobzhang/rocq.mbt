// Port of tactics/btermdn.ml (discrimination nets with bounded depth).
//
// Deviations:
// * The functor [Btermdn.Make(Z)] is the generic struct [Btermdn[Z]]
//   ([Z : Compare] is [Z.compare]) with [Btermdn::empty()], [add], [rmv] and
//   [lookup]; its [pattern] type, which does not depend on [Z], is
//   [BtermdnPattern], and [pattern] / [pattern_syntactic] / [constr_pattern]
//   are the top-level [btermdn_pattern], [btermdn_pattern_syntactic],
//   [btermdn_constr_pattern]. [cache] is [BtermdnCache]
//   ([btermdn_empty_cache()]), [syntactic] is [BtermdnSyntactic]
//   ([btermdn_empty_syntactic]). Lookup results are [@list.List]s.
// * The private types keep their constructors, with a prefix where they
//   would be ambiguous in the package: [term_label] is [BtdnTermLabel],
//   [approx] is [BtdnApprox], [partial_constr] is [BtdnPartialConstr]
//   ([Constr] / [PartialConstr] are [PcConstr] / [PcPartial]), [partial_pat]
//   is [BtdnPartialPat] ([Pattern] / [PartialPat] are [PpPattern] /
//   [PpPartial]). [compare_term_label] is the [Compare] implementation of
//   [BtdnTermLabel]; the [Stdlib.compare] fallback is ported as the order of
//   OCaml's runtime representation (constant constructors in declaration
//   order, then [GRLabel], then [ProjLabel]). [GlobRef.UserOrd.compare] and
//   [Projection.Repr.UserOrd.compare] are [@kernel.GlobRef::raw_compare] and
//   [@kernel.ProjRepr::raw_compare].
// * The mutually recursive local functions of [constr_val_discr],
//   [constr_pat_discr] and [constr_pat_discr_syntactic] are top-level
//   functions taking their environment ([BtdnValCtx] for the first).
// * The [Environ.Q*] canonizations are the [canonize] methods; the
//   [QConstant.Map] / [QProjection.Repr.Map] tables are sorted maps and
//   sets whose keys are canonized at every operation, as [QMap] does.
// * The debug printers of [debug] ("dnet-decomp") cannot raise: when
//   [Printer.pr_leconstr_env] raises, the term is printed with
//   [Termops.Internal.print_constr_env]; when [Printer.pr_lconstr_pattern_env]
//   raises, the pattern is printed as [<in exception printer>].
// * [Reductionops.clos_whd_flags] cannot raise in the MoonBit port, so the
//   [try ... with e when CErrors.noncritical e -> t] around it in
//   [approximate] is not needed.
// * [CList.skipn] / [CList.firstn] on a too short list (or a negative count)
//   raise an uncaught [Failure] upstream; here they abort with the same
//   message.

///|
/// [dnet_depth]
pub let dnet_depth : Ref[Int32] = { val: 8, }

///|
/// [debug]
let btdn_debug_dnet_decomp : @lib.CDebugT = @lib.CDebug::create(
  name="dnet-decomp",
) catch {
  _ => abort("CDebug.create dnet-decomp")
}

///|
/// [debug pp], for printers that cannot raise (see the header).
fn btdn_debug(pp : () -> @lib.Pp) -> Unit {
  btdn_debug_dnet_decomp(() => pp()) catch {
    _ => ()
  }
}

///|
fn btdn_pr_leconstr_env(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @lib.Pp {
  @printing.pr_leconstr_env(env, sigma, t) catch {
    _ => @engine.Internal::print_constr_env(env, sigma, t)
  }
}

///|
fn btdn_pr_lconstr_pattern_env(
  env : @kernel.Env,
  p : @pretyping.ConstrPattern,
) -> @lib.Pp {
  @printing.pr_lconstr_pattern_env(env, @engine.EvarMap::empty(), p) catch {
    _ => @lib.str("<in exception printer>")
  }
}

// ------------------------------------------------------------------------
// Labels
// ------------------------------------------------------------------------

///|
/// [term_label]
priv enum BtdnTermLabel {
  GRLabel(@kernel.GlobRef)
  /// [ProjLabel (p, n)] represents a possibly partially applied projection
  /// [p] with [n] arguments missing to be fully applied. [n] is always zero
  /// for labels derived from [Proj] terms but can be greater than zero for
  /// labels derived from compatibility constants.
  ProjLabel(@kernel.ProjRepr, Int32)
  ProdLabel
  SortLabel
  CaseLabel
  LamLabel
}

///|
/// The position of a label in OCaml's [Stdlib.compare] order: constant
/// constructors (immediates, in declaration order) come before the
/// non-constant ones (blocks, by tag).
fn btdn_term_label_rank(t : BtdnTermLabel) -> Int32 {
  match t {
    ProdLabel => 0
    SortLabel => 1
    CaseLabel => 2
    LamLabel => 3
    GRLabel(_) => 4
    ProjLabel(_, _) => 5
  }
}

///|
/// [compare_term_label]
impl Compare for BtdnTermLabel with fn compare(t1, t2) {
  match (t1, t2) {
    (GRLabel(gr1), GRLabel(gr2)) => @kernel.GlobRef::raw_compare(gr1, gr2)
    (ProjLabel(p1, n1), ProjLabel(p2, n2)) => {
      let c = n1.compare(n2)
      if c != 0 {
        c
      } else {
        @kernel.ProjRepr::raw_compare(p1, p2)
      }
    }
    _ => btdn_term_label_rank(t1).compare(btdn_term_label_rank(t2))
  }
}

///|
impl Eq for BtdnTermLabel with fn equal(t1, t2) {
  Compare::compare(t1, t2) == 0
}

///|
/// [Projection.Repr.print]
fn btdn_pr_proj_repr(p : @kernel.ProjRepr) -> @lib.Pp {
  p.ind.mind.print() +
  @lib.str(".") +
  @lib.int(p.ind.idx) +
  @lib.str(".") +
  @lib.surround(@lib.int(p.arg))
}

///|
/// [GlobRef.print]
fn btdn_pr_globref(gr : @kernel.GlobRef) -> @lib.Pp {
  match gr {
    VarRef(x) => @lib.str(x)
    ConstRef(x) => x.print()
    IndRef({ mind: m, idx: i, }) =>
      @lib.surround(m.print() + @lib.strbrk(", ") + @lib.int(i))
    ConstructRef({ ind: { mind: m, idx: i, }, idx: j, }) =>
      @lib.surround(
        m.print() +
        @lib.strbrk(", ") +
        @lib.int(i) +
        @lib.strbrk(", ") +
        @lib.int(j),
      )
  }
}

///|
/// [pr_term_label]
fn btdn_pr_term_label(l : BtdnTermLabel) -> @lib.Pp {
  match l {
    GRLabel(gr) => @lib.str("GRLabel(") + btdn_pr_globref(gr) + @lib.str(")")
    ProjLabel(proj, i) =>
      @lib.str("ProjLabel(") +
      btdn_pr_proj_repr(proj) +
      @lib.str(", ") +
      @lib.int(i) +
      @lib.str(")")
    ProdLabel => @lib.str("ProdLabel")
    SortLabel => @lib.str("SortLabel")
    CaseLabel => @lib.str("CaseLabel")
    LamLabel => @lib.str("LamLabel")
  }
}

///|
/// [pr_lookup_res]
fn[R] btdn_pr_lookup_res(
  pr_res : (R) -> @lib.Pp,
  r : DnLookupRes[R],
) -> @lib.Pp {
  match r {
    Label(lbl) => @lib.str("Label(") + @lib.hv(2, pr_res(lbl)) + @lib.str(")")
    Nothing => @lib.str("Nothing")
    Everything => @lib.str("Everything")
  }
}

///|
/// [evaluable_constant c env ts]
fn btdn_evaluable_constant(
  c : @kernel.Constant,
  env : @kernel.Env,
  ts : @kernel.TransparentState?,
) -> Bool {
  // This is a hack to work around a broken Print Module implementation,
  // see bug #2668.
  (if env.mem_constant(c) { env.evaluable_constant(c) } else { true }) &&
  (match ts {
    None => true
    Some(ts) => @pretyping.PrimitiveProjections::is_transparent_constant(ts, c)
  })
}

///|
/// [evaluable_named id env ts]
fn btdn_evaluable_named(
  id : String,
  env : @kernel.Env,
  ts : @kernel.TransparentState?,
) -> Bool {
  // [try Environ.evaluable_named id env with Not_found -> true]
  (if env.mem_named(id) { env.evaluable_named(id) } else { true }) &&
  (match ts {
    None => true
    Some(ts) => ts.is_transparent_variable(id)
  })
}

///|
/// [evaluable_projection p env ts]
fn btdn_evaluable_projection(
  p : @kernel.ProjRepr,
  _env : @kernel.Env,
  ts : @kernel.TransparentState?,
) -> Bool {
  match ts {
    None => true
    Some(ts) => ts.is_transparent_projection(p)
  }
}

///|
/// [CList.skipn]: aborts where OCaml raises [Failure "List.skipn"].
fn[A] btdn_skipn(n : Int32, l : @list.List[A]) -> @list.List[A] {
  if n < 0 || n > l.length() {
    abort("List.skipn")
  }
  l.drop(n)
}

///|
/// [CList.firstn]: aborts where OCaml raises [Failure "firstn"].
fn[A] btdn_firstn(n : Int32, l : @list.List[A]) -> @list.List[A] {
  if n < 0 || n > l.length() {
    abort("firstn")
  }
  l.take(n)
}

///|
/// [decomp_constant c args]
fn[A] btdn_decomp_constant(
  c : @kernel.Constant,
  args : @list.List[A],
) -> ((@kernel.ProjRepr, Int32)?, @list.List[A]) {
  match @pretyping.PrimitiveProjections::find_opt(c) {
    None => (None, args)
    Some(p) => {
      let n_args_needed = p.npars + 1 // +1 for the record value itself
      let n_args_given = args.length()
      let n_args_missing = btdn_max(n_args_needed - n_args_given, 0)
      // we do not drop the record value from the stack
      let n_args_drop = btdn_min(n_args_needed - 1, n_args_given)
      (Some((p, n_args_missing)), btdn_skipn(n_args_drop, args))
    }
  }
}

///|
/// [label_of_opaque_constant c stack]
fn[A] btdn_label_of_opaque_constant(
  c : @kernel.Constant,
  stack : @list.List[A],
) -> (BtdnTermLabel, @list.List[A]) {
  match btdn_decomp_constant(c, stack) {
    (None, stack) => (GRLabel(ConstRef(c)), stack)
    (Some((p, i)), stack) => (ProjLabel(p, i), stack)
  }
}

// ------------------------------------------------------------------------
// Terms
// ------------------------------------------------------------------------

///|
/// [constr_res]
type BtdnConstrRes = DnLookupRes[(BtdnTermLabel, @list.List[BtdnPartialConstr])]

///|
/// [partial_constr]
priv enum BtdnPartialConstr {
  PcConstr(@kernel.Constr)
  PcPartial(BtdnConstrRes)
}

///|
/// [pr_constr_res]
fn btdn_pr_constr_res(
  pr_constr : (@kernel.Constr) -> @lib.Pp,
  cr : BtdnConstrRes,
) -> @lib.Pp {
  let pr_partial_constr = (pc : BtdnPartialConstr) => {
    match pc {
      PcConstr(c) =>
        @lib.str("Constr(") + @lib.hv(2, pr_constr(c)) + @lib.str(")")
      PcPartial(pc) =>
        @lib.str("PartialConstr([") +
        @lib.hv(2, btdn_pr_constr_res(pr_constr, pc)) +
        @lib.str("])")
    }
  }
  let aux = (x : (BtdnTermLabel, @list.List[BtdnPartialConstr])) => {
    let (lbl, pcs) = x
    btdn_pr_term_label(lbl) +
    @lib.str(",") +
    @lib.prlist_with_sep(() => @lib.str(","), pr_partial_constr, pcs)
  }
  btdn_pr_lookup_res(aux, cr)
}

///|
/// [res ds p] of [decomp_lambda_constr]
fn btdn_lambda_constr_res(
  ds : @list.List[@kernel.Constr],
  p : BtdnPartialConstr,
) -> BtdnConstrRes {
  match ds {
    Empty => abort("assert false")
    More(ty, tail=ds) => {
      let mut acc : BtdnConstrRes = Label(
        (LamLabel, @list.List([PcConstr(ty), p])),
      )
      for ty in ds {
        acc = Label((LamLabel, @list.List([PcConstr(ty), PcPartial(acc)])))
      }
      acc
    }
  }
}

///|
/// [decomp_app c stack] of [decomp_lambda_constr]: the head of the term (as
/// returned by [EConstr.kind]) and, if it is a projection, the projection and
/// its number of missing arguments, with the remaining arguments.
fn btdn_lambda_constr_decomp_app(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  stack : @list.List[@kernel.Constr],
) -> (@kernel.Constr, ((@kernel.ProjRepr, Int32)?, @list.List[@kernel.Constr])) {
  let k = @engine.kind(sigma, c)
  match k {
    App(f, args) =>
      btdn_lambda_constr_decomp_app(sigma, f, @list.List(args).concat(stack))
    Const(c, _) => (k, btdn_decomp_constant(c, stack))
    Proj(p, _, c) => (k, (Some((p.repr, 0)), stack.prepend(c)))
    _ => (k, (None, stack))
  }
}

///|
/// [decomp_lambda_constr env sigma ts decomp ty c]
fn btdn_decomp_lambda_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ts : @kernel.TransparentState?,
  decomp : (@list.List[BtdnPartialConstr], @kernel.Constr) -> BtdnConstrRes raise,
  ty : @kernel.Constr,
  c : @kernel.Constr,
) -> BtdnConstrRes raise {
  let empty_stack : @list.List[BtdnPartialConstr] = @list.List([])
  fn go(
    numds : Int32,
    ds : @list.List[@kernel.Constr],
    p : @kernel.Constr,
  ) -> BtdnConstrRes raise {
    match btdn_lambda_constr_decomp_app(sigma, p, @list.List([])) {
      (Lambda(_, ty, c), (None, Empty)) => {
        let ds = ds.prepend(ty)
        go(numds + 1, ds, c)
      }
      (_, (None, Empty)) => {
        // this is neither a lambda nor an application
        let r = decomp(empty_stack, p)
        if ds.is_empty() {
          abort("assert false")
        }
        match r {
          // there are left-over lambdas and the body is discriminating
          Label(_) => btdn_lambda_constr_res(ds, PcConstr(p))
          Nothing | Everything => Everything
        }
      }
      (f, (None, args)) => {
        // this is an application whose head [f] is not a projection
        let nargs = args.length()
        let n = btdn_min(numds, nargs)
        let ds = btdn_skipn(n, ds)
        let args = btdn_firstn(nargs - n, args)
        let p = @engine.mk_app_e(@engine.of_kind(f), args.to_array())
        let p = @engine.Vars::lift(-n, p)
        let r = decomp(empty_stack, p)
        if ds.is_empty() {
          r // no more remaining lambdas
        } else {
          match r {
            Label(_) => btdn_lambda_constr_res(ds, PcConstr(p))
            Nothing | Everything => Everything
          }
        }
      }
      (_, (Some((p, _)), _)) if btdn_evaluable_projection(p, env, ts) =>
        Everything
      (_, (Some((p, args_missing)), args)) => {
        // We have [num_params + |args| - args_missing] virtual arguments
        // left.
        let params = p.npars
        let nargs = args.length()
        let total_nargs = params + nargs - args_missing
        let n = btdn_min(numds, total_nargs)
        let ds = btdn_skipn(n, ds)
        let args = btdn_firstn(btdn_max(0, nargs - n), args)
        let args = args.map(c => PcConstr(c))
        let args_missing = args_missing + btdn_max(0, n - nargs)
        let p : BtdnConstrRes = Label((ProjLabel(p, args_missing), args))
        match ds {
          Empty => p
          _ => btdn_lambda_constr_res(ds, PcPartial(p))
        }
      }
    }
  }

  go(1, @list.List([ty]), c)
}

// The pattern view functions below try to overapproximate βι-neutral terms
// up to η-conversion. Some historical design choices are still incorrect
// w.r.t. to this specification. TODO: try to make them follow the spec.

///|
/// [unfold_flags ts]
fn btdn_unfold_flags(ts : @kernel.TransparentState?) -> @kernel.Reds {
  let ts = match ts {
    None => @kernel.transparent_state_full
    Some(ts) => ts
  }
  // Only use betadeltazeta, iota and fix are computationally explosive
  @kernel.mkflags([@kernel.fBETA, @kernel.fDELTA, @kernel.fZETA]).add_transparent(
    ts,
  )
}

///|
/// [approx]: head of a transparent constant body, reduced under its lambdas.
/// Only heads no conversion can unfold become labels, as e.g. auto converts
/// closed terms with full transparency.
priv enum BtdnApprox {
  /// Matches anything
  SStar
  /// Application of a rigid head
  SRigid(BtdnTermLabel, @list.List[BtdnApprox])
  /// [SArg (k, nargs)] is the neutral application of the variable
  /// [Rel (n - k)] bound under [n] binders to [nargs] arguments
  SArg(Int32, Int32)
  /// [SProj (p, c, n)] is the projection of [c], applied to [n] arguments
  SProj(@kernel.ProjRepr, BtdnApprox, Int32)
  /// Neutral case on a variable, see [SArg]
  SCase(Int32, Int32)
}

///|
let btdn_approx_depth : Int32 = 4

///|
/// [approximate env sigma ts n depth t]
fn btdn_approximate(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ts : @kernel.TransparentState?,
  n : Int32,
  depth : Int32,
  t : @kernel.Constr,
) -> BtdnApprox raise {
  if depth == 0 {
    return SStar
  }
  let t = @pretyping.clos_whd_flags(btdn_unfold_flags(ts), env, sigma, t)
  let (h, args) = @engine.decompose_app_e(sigma, t)
  let nargs = args.length()
  let sub = (a : @kernel.Constr) => {
    btdn_approximate(env, sigma, ts, n, depth - 1, a)
  }
  let subs = (l : @list.List[@kernel.Constr]) => l.map(sub)
  match @engine.kind(sigma, h) {
    Rel(k) if k <= n => SArg(n - k, nargs)
    Construct(c, _) =>
      SRigid(GRLabel(ConstructRef(c.canonize())), subs(@list.List(args)))
    Ind(i, _) => SRigid(GRLabel(IndRef(i.canonize())), subs(@list.List(args)))
    Const(c, _) if !btdn_evaluable_constant(c, env, ts) =>
      match env.lookup_constant_opt(c) {
        Some({ const_body: Undef(_) | OpaqueDef(_), .. }) => {
          let c = c.canonize()
          let (lbl, rest) = btdn_label_of_opaque_constant(c, @list.List(args))
          SRigid(lbl, subs(rest))
        }
        Some(_) | None => SStar
      }
    Var(id) if !btdn_evaluable_named(id, env, ts) =>
      match env.lookup_named(id) {
        Some(NLocalAssum(_)) =>
          SRigid(GRLabel(VarRef(id)), subs(@list.List(args)))
        Some(NLocalDef(_)) => SStar
        None => SStar
      }
    Sort(_) if nargs == 0 => SRigid(SortLabel, @list.List([]))
    Prod(_, d, _) if nargs == 0 =>
      SRigid(ProdLabel, @list.List([sub(d), SStar]))
    Proj(p, _, c) =>
      if btdn_evaluable_projection(p.repr, env, ts) {
        SProj(p.repr, sub(c), nargs)
      } else {
        SStar
      }
    Case(_, _, _, _, _, c, _) if @engine.kind(sigma, c) is Rel(k) && k <= n =>
      SCase(n - k, nargs)
    _ => SStar
  }
}

///|
/// [is_eta_constructor env l]
fn btdn_is_eta_constructor(env : @kernel.Env, l : BtdnTermLabel) -> Bool {
  match l {
    GRLabel(ConstructRef({ ind: { mind, .. }, .. })) if !env.mem_mind(mind) =>
      true
    GRLabel(ConstructRef({ ind: { mind, idx: i, }, .. })) => {
      let mib = env.lookup_mind(mind)
      match mib.mind_packets[i].mind_record {
        PrimRecord(..) => mib.mind_finite is BiFinite
        NotRecord | FakeRecord => false
      }
    }
    _ => false
  }
}

///|
/// [Btermdn.cache]: cache of head approximations of transparent constants,
/// shared by the dnets of a hint database. It must only be used with a
/// single transparent state. Entries are checked against the constant body,
/// which closing a section changes in place.
struct BtermdnCache {
  mut map : @sorted_map.SortedMap[
    @kernel.Constant,
    (@kernel.ConstantBody, Int32, BtdnApprox),
  ]
}

///|
/// [Btermdn.empty_cache ()]
pub fn btermdn_empty_cache() -> BtermdnCache {
  { map: @sorted_map.SortedMap::empty(), }
}

///|
/// [Btermdn.syntactic]: heads labelled by the syntactic patterns
/// (Hint Extern) of a dnet: goals keep wildcards for them, since such
/// patterns match them rigidly.
struct BtermdnSyntactic {
  syn_consts : @sorted_set.SortedSet[@kernel.Constant]
  syn_projs : @sorted_set.SortedSet[@kernel.ProjRepr]
}

///|
/// [Btermdn.empty_syntactic]
pub let btermdn_empty_syntactic : BtermdnSyntactic = {
  syn_consts: @sorted_set.SortedSet::empty(),
  syn_projs: @sorted_set.SortedSet::empty(),
}

///|
/// [is_syntactic_const env syn c]
fn btdn_is_syntactic_const(
  _env : @kernel.Env,
  syn : BtermdnSyntactic,
  c : @kernel.Constant,
) -> Bool {
  syn.syn_consts.contains(c.canonize()) ||
  (match @pretyping.PrimitiveProjections::find_opt(c) {
    Some(p) => syn.syn_projs.contains(p.canonize())
    None => false
  })
}

///|
/// [const_approx env sigma ts cache c]
fn btdn_const_approx(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ts : @kernel.TransparentState?,
  cache : BtermdnCache,
  c : @kernel.Constant,
) -> (Int32, BtdnApprox) raise {
  match env.lookup_constant_opt(c) {
    None => (0, SStar)
    Some(cb) =>
      match cache.map.get(c.canonize()) {
        Some((cb_, n, s)) if physical_equal(cb_, cb) => (n, s)
        _ => {
          let ans = match cb.const_body {
            Def(b) => {
              let b = @engine.of_constr(b)
              let mut env = env
              let mut n = 0
              let mut b = b
              // [strip env n b]
              while @engine.kind(sigma, b) is Lambda(na, ty, body) {
                env = @engine.push_rel(LocalAssum(na, ty), env)
                n = n + 1
                b = body
              }
              (n, btdn_approximate(env, sigma, ts, n, btdn_approx_depth, b))
            }
            _ => (0, SStar)
          }
          let (n, s) = ans
          cache.map = cache.map.insert(c.canonize(), (cb, n, s))
          ans
        }
      }
  }
}

///|
/// The environment of the local functions of [constr_val_discr].
priv struct BtdnValCtx {
  apx : (BtermdnCache, BtermdnSyntactic)?
  env : @kernel.Env
  sigma : @engine.EvarMap
  ts : @kernel.TransparentState?
}

///|
/// [neutral t]
fn btdn_neutral(ctx : BtdnValCtx, t : @kernel.Constr) -> Bool {
  let (h, _) = @engine.decompose_app_e(ctx.sigma, t)
  match @engine.kind(ctx.sigma, h) {
    Rel(_) => true
    Var(id) =>
      match ctx.env.lookup_named(id) {
        Some(NLocalAssum(_)) => true
        Some(NLocalDef(_)) => false
        None => false
      }
    Const(c, _) =>
      match ctx.env.lookup_constant_opt(c) {
        Some({ const_body: Undef(_) | OpaqueDef(_), .. }) => true
        Some(_) | None => false
      }
    Proj(_, _, c) => btdn_neutral(ctx, c)
    _ => false
  }
}

///|
/// [stuck_proj p c stack]
fn btdn_stuck_proj(
  p : @kernel.ProjRepr,
  c : @kernel.Constr,
  stack : @list.List[BtdnPartialConstr],
) -> BtdnConstrRes {
  Label((ProjLabel(p.canonize(), 0), stack.prepend(PcConstr(c))))
}

///|
/// [stars k]
fn btdn_stars(k : Int32) -> @list.List[BtdnPartialConstr] {
  if k < 0 {
    abort("List.init")
  }
  @list.List::repeat(k, PcPartial(Everything))
}

///|
/// [decomp_with stack pc]
fn btdn_decomp_with(
  ctx : BtdnValCtx,
  stack : @list.List[BtdnPartialConstr],
  pc : BtdnPartialConstr,
) -> BtdnConstrRes raise {
  match pc {
    PcConstr(t) =>
      match btdn_val_decomp(ctx, stack, t) {
        Nothing => Everything // non-indexable terms can be unlocked by reduction
        Label(_) | Everything as r => r
      }
    PcPartial(r) => if stack.is_empty() { r } else { Everything }
  }
}

///|
/// [child cache syn args s]
fn btdn_child(
  ctx : BtdnValCtx,
  cache : BtermdnCache,
  syn : BtermdnSyntactic,
  args : Array[BtdnPartialConstr],
  s : BtdnApprox,
) -> BtdnPartialConstr raise {
  match s {
    SArg(j, 0) => args[j]
    _ => PcPartial(btdn_eval(ctx, cache, syn, args, @list.List([]), s))
  }
}

///|
/// [eval cache syn args extra s]
fn btdn_eval(
  ctx : BtdnValCtx,
  cache : BtermdnCache,
  syn : BtermdnSyntactic,
  args : Array[BtdnPartialConstr],
  extra : @list.List[BtdnPartialConstr],
  s : BtdnApprox,
) -> BtdnConstrRes raise {
  match s {
    SStar => Everything
    SRigid(l, _) if btdn_is_eta_constructor(ctx.env, l) => Everything
    SRigid(l, ch) =>
      Label(
        (l, ch.map(s => btdn_child(ctx, cache, syn, args, s)).concat(extra)),
      )
    SArg(j, k) => btdn_decomp_with(ctx, btdn_stars(k).concat(extra), args[j])
    SProj(p, s_, k) =>
      match btdn_field_of_approx(ctx, cache, syn, p, args, s_) {
        Some(pc) => btdn_decomp_with(ctx, btdn_stars(k).concat(extra), pc)
        None =>
          match s_ {
            SArg(j, 0) =>
              match args[j] {
                PcConstr(c) if btdn_neutral(ctx, c) =>
                  btdn_stuck_proj(p, c, btdn_stars(k).concat(extra))
                PcConstr(_) | PcPartial(_) => Everything
              }
            SStar | SRigid(_) | SArg(_) | SProj(_) | SCase(_) => Everything
          }
      }
    SCase(j, k) =>
      match args[j] {
        PcConstr(c) if btdn_neutral(ctx, c) => {
          let stack = btdn_stars(k).concat(extra)
          match btdn_val_decomp(ctx, stack, c) {
            Label(_) | Nothing as res =>
              Label((CaseLabel, stack.prepend(PcPartial(res))))
            Everything => Everything
          }
        }
        PcConstr(_) | PcPartial(_) => Everything
      }
  }
}

///|
/// [field_index p]
fn btdn_field_index(p : @kernel.ProjRepr) -> Int32 {
  p.npars + p.arg
}

///|
/// [field_of_approx cache syn p args s]
fn btdn_field_of_approx(
  ctx : BtdnValCtx,
  cache : BtermdnCache,
  syn : BtermdnSyntactic,
  p : @kernel.ProjRepr,
  args : Array[BtdnPartialConstr],
  s : BtdnApprox,
) -> BtdnPartialConstr? raise {
  match s {
    SArg(j, 0) => btdn_field_of_partial(ctx, cache, syn, p, args[j])
    SRigid(GRLabel(ConstructRef(_)), ch) =>
      ch.nth(btdn_field_index(p)).map(s => btdn_child(ctx, cache, syn, args, s))
    _ => None
  }
}

///|
/// [field_of_partial cache syn p pc]
fn btdn_field_of_partial(
  ctx : BtdnValCtx,
  cache : BtermdnCache,
  syn : BtermdnSyntactic,
  p : @kernel.ProjRepr,
  pc : BtdnPartialConstr,
) -> BtdnPartialConstr? raise {
  match pc {
    PcPartial(_) => None
    PcConstr(t) => {
      let (h, a) = @engine.decompose_app_e(ctx.sigma, t)
      match @engine.kind(ctx.sigma, h) {
        Construct(_) => {
          let i = btdn_field_index(p)
          if i < a.length() {
            Some(PcConstr(a[i]))
          } else {
            None
          }
        }
        Const(d, _) if btdn_evaluable_constant(d, ctx.env, ctx.ts) => {
          let (n, s) = btdn_const_approx(ctx.env, ctx.sigma, ctx.ts, cache, d)
          if a.length() < n {
            None
          } else {
            let dargs = Array::makei(n, i => PcConstr(a[i]))
            btdn_field_of_approx(ctx, cache, syn, p, dargs, s)
          }
        }
        _ => None
      }
    }
  }
}

///|
/// [approx_const apx c stack]
fn btdn_approx_const(
  ctx : BtdnValCtx,
  c : @kernel.Constant,
  stack : @list.List[BtdnPartialConstr],
) -> BtdnConstrRes raise {
  match ctx.apx {
    None => Everything
    Some((cache, syn)) =>
      if btdn_is_syntactic_const(ctx.env, syn, c) {
        Everything
      } else {
        let (n, s) = btdn_const_approx(ctx.env, ctx.sigma, ctx.ts, cache, c)
        if stack.length() < n {
          Everything
        } else {
          let args = btdn_firstn(n, stack).to_array()
          btdn_eval(ctx, cache, syn, args, btdn_skipn(n, stack), s)
        }
      }
  }
}

///|
/// [approx_proj apx p c stack]
fn btdn_approx_proj(
  ctx : BtdnValCtx,
  p : @kernel.ProjRepr,
  c : @kernel.Constr,
  stack : @list.List[BtdnPartialConstr],
) -> BtdnConstrRes raise {
  match ctx.apx {
    None => Everything
    Some((cache, syn)) =>
      if syn.syn_projs.contains(p) {
        Everything
      } else {
        match btdn_field_of_partial(ctx, cache, syn, p, PcConstr(c)) {
          Some(pc) => btdn_decomp_with(ctx, stack, pc)
          None =>
            if btdn_neutral(ctx, c) {
              btdn_stuck_proj(p, c, stack)
            } else {
              Everything
            }
        }
      }
  }
}

///|
/// [decomp stack t] of [constr_val_discr]
fn btdn_val_decomp(
  ctx : BtdnValCtx,
  stack : @list.List[BtdnPartialConstr],
  t : @kernel.Constr,
) -> BtdnConstrRes raise {
  let env = ctx.env
  let sigma = ctx.sigma
  let ts = ctx.ts
  btdn_debug(() => {
    @lib.str("constr_val_discr.decomp input: ") +
    btdn_pr_leconstr_env(env, sigma, t)
  })
  let out : BtdnConstrRes = match @engine.kind(sigma, t) {
    App(f, l) => {
      // [Array.fold_right (fun a l -> Constr a :: l) l stack]
      let mut stack = stack
      for i = l.length() - 1; i >= 0; i = i - 1 {
        stack = stack.prepend(PcConstr(l[i]))
      }
      btdn_val_decomp(ctx, stack, f)
    }
    Proj(p, _, c) if btdn_evaluable_projection(p.repr, env, ts) =>
      btdn_approx_proj(ctx, p.repr, c, stack)
    Proj(p, _, c) => {
      let p = p.canonize()
      Label((ProjLabel(p.repr, 0), stack.prepend(PcConstr(c))))
    }
    Cast(c, _, _) => btdn_val_decomp(ctx, stack, c)
    Const(c, _) if btdn_evaluable_constant(c, env, ts) =>
      btdn_approx_const(ctx, c, stack)
    Const(c, _) => {
      let c = c.canonize()
      Label(btdn_label_of_opaque_constant(c, stack))
    }
    Ind(ind_sp, _) => {
      let ind_sp = ind_sp.canonize()
      Label((GRLabel(IndRef(ind_sp)), stack))
    }
    Construct({ ind, .. }, u) if ctx.apx is Some(_) &&
      @kernel.is_record_with_eta(
        @kernel.lookup_mind_specif(env, ind),
        @engine.EInstance::kind(sigma, u),
      ) =>
      // XXX we should also do that when not approximating
      Everything
    Construct(cstr_sp, _) => {
      let cstr_sp = cstr_sp.canonize()
      Label((GRLabel(ConstructRef(cstr_sp)), stack))
    }
    Var(id) if btdn_evaluable_named(id, env, ts) => Everything
    Var(id) => Label((GRLabel(VarRef(id)), stack))
    Prod(_, d, c) => Label((ProdLabel, @list.List([PcConstr(d), PcConstr(c)])))
    Lambda(_, d, c) if stack.is_empty() =>
      btdn_decomp_lambda_constr(
        env,
        sigma,
        ts,
        (stack, t) => btdn_val_decomp(ctx, stack, t),
        d,
        c,
      )
    Lambda(_) => Everything
    Sort(_) => Label((SortLabel, @list.List([])))
    Evar(_) => Everything
    Case(_, _, _, _, _, c, _) if @engine.is_meta(
        sigma,
        @engine.decompose_app_e(sigma, c).0,
      ) => Everything
    Case(_, _, _, _, _, c, _) =>
      match btdn_val_decomp(ctx, stack, c) {
        Label((GRLabel(ConstructRef(_)), _)) => Everything // over-approximating w.r.t. [fMATCH]
        Label(_) | Nothing as res =>
          Label((CaseLabel, stack.prepend(PcPartial(res))))
        Everything => Everything
      }
    Rel(_)
    | Meta(_)
    | LetIn(_)
    | Fix(_)
    | CoFix(_)
    | Int(_)
    | Float(_)
    | String(_)
    | Array(_) => Nothing
  }
  btdn_debug(() => {
    @lib.str("constr_val_discr.decomp output: ") +
    btdn_pr_constr_res(t => btdn_pr_leconstr_env(env, sigma, t), out)
  })
  out
}

///|
/// [constr_val_discr ~apx env sigma ts t]
fn btdn_constr_val_discr(
  apx : (BtermdnCache, BtermdnSyntactic)?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ts : @kernel.TransparentState?,
  t : BtdnPartialConstr,
) -> BtdnConstrRes raise {
  let ctx = { apx, env, sigma, ts, }
  // [decomp_partial [] t]
  match t {
    PcConstr(t) => btdn_val_decomp(ctx, @list.List([]), t)
    PcPartial(res) => res
  }
}

// ------------------------------------------------------------------------
// Patterns
// ------------------------------------------------------------------------

///|
/// [pat_res]
type BtdnPatRes = (BtdnTermLabel, @list.List[BtdnPartialPat])?

///|
/// [partial_pat]
priv enum BtdnPartialPat {
  PpPattern(@pretyping.ConstrPattern)
  PpPartial(BtdnPatRes)
}

///|
/// [pr_pat_res]
fn btdn_pr_pat_res(
  pr_pat : (@pretyping.ConstrPattern) -> @lib.Pp,
  cr : BtdnPatRes,
) -> @lib.Pp {
  let pr_partial_pat = (pc : BtdnPartialPat) => {
    match pc {
      PpPattern(c) =>
        @lib.str("Pattern(") + @lib.hv(2, pr_pat(c)) + @lib.str(")")
      PpPartial(pc) =>
        @lib.str("PartialPat([") +
        @lib.hv(2, btdn_pr_pat_res(pr_pat, pc)) +
        @lib.str("])")
    }
  }
  let aux = (x : (BtdnTermLabel, @list.List[BtdnPartialPat])) => {
    let (lbl, pcs) = x
    btdn_pr_term_label(lbl) +
    @lib.str(",") +
    @lib.prlist_with_sep(() => @lib.str(","), pr_partial_pat, pcs)
  }
  match cr {
    Some(x) => @lib.str("Some(") + @lib.hv(2, aux(x)) + @lib.str(")")
    None => @lib.str("None")
  }
}

///|
/// [res ds p] of [decomp_lambda_pat]
fn btdn_lambda_pat_res(
  ds : @list.List[@pretyping.ConstrPattern],
  p : BtdnPartialPat,
) -> BtdnPatRes {
  match ds {
    Empty => abort("assert false")
    More(ty, tail=ds) => {
      let mut acc : BtdnPatRes = Some(
        (LamLabel, @list.List([PpPattern(ty), p])),
      )
      for ty in ds {
        acc = Some((LamLabel, @list.List([PpPattern(ty), PpPartial(acc)])))
      }
      acc
    }
  }
}

///|
/// [decomp_app p stack] of [decomp_lambda_pat]
fn btdn_lambda_pat_decomp_app(
  p : @pretyping.ConstrPattern,
  stack : @list.List[@pretyping.ConstrPattern],
) -> (
  @pretyping.ConstrPattern,
  ((@kernel.ProjRepr, Int32)?, @list.List[@pretyping.ConstrPattern]),
) {
  match p {
    PApp(f, args) =>
      btdn_lambda_pat_decomp_app(f, @list.List(args).concat(stack))
    PRef(ConstRef(c)) => (p, btdn_decomp_constant(c, stack))
    PProj(pr, c) => (p, (Some((pr.repr, 0)), stack.prepend(c)))
    _ => (p, (None, stack))
  }
}

///|
/// [decomp_lambda_pat env ts decomp ty c]
fn btdn_decomp_lambda_pat(
  env : @kernel.Env,
  ts : @kernel.TransparentState?,
  decomp : (@list.List[BtdnPartialPat], @pretyping.ConstrPattern) -> BtdnPatRes,
  ty : @pretyping.ConstrPattern,
  c : @pretyping.ConstrPattern,
) -> BtdnPatRes {
  let empty_stack : @list.List[BtdnPartialPat] = @list.List([])
  fn go(
    numds : Int32,
    ds : @list.List[@pretyping.ConstrPattern],
    p : @pretyping.ConstrPattern,
  ) -> BtdnPatRes {
    match btdn_lambda_pat_decomp_app(p, @list.List([])) {
      (PLambda(_, ty, c), (None, Empty)) => {
        let ds = ds.prepend(ty)
        go(numds + 1, ds, c)
      }
      (_, (None, Empty)) => {
        // this is neither a lambda nor an application
        let r = decomp(empty_stack, p)
        if ds.is_empty() {
          abort("assert false")
        }
        match r {
          // there are left-over lambdas and the body is discriminating
          Some(_) => btdn_lambda_pat_res(ds, PpPattern(p))
          None => None
        }
      }
      (f, (None, args)) => {
        // this is an application whose head [f] is not a projection
        let nargs = args.length()
        let n = btdn_min(numds, nargs)
        let ds = btdn_skipn(n, ds)
        let args = btdn_firstn(nargs - n, args)
        let p : @pretyping.ConstrPattern = PApp(f, args.to_array())
        let p = @pretyping.lift_pattern(-n, p)
        let r = decomp(empty_stack, p)
        if ds.is_empty() {
          r // no more remaining lambdas
        } else {
          match r {
            // there are left-over lambdas and the body is discriminating
            Some(_) => btdn_lambda_pat_res(ds, PpPattern(p))
            None => None
          }
        }
      }
      (_, (Some((p, _)), _)) if btdn_evaluable_projection(p, env, ts) => None
      (_, (Some((p, args_missing)), args)) => {
        // We have [num_params + |args| - args_missing] virtual arguments
        // left.
        let params = p.npars
        let nargs = args.length()
        let total_nargs = params + nargs - args_missing
        let n = btdn_min(numds, total_nargs)
        let ds = btdn_skipn(n, ds)
        let args = btdn_firstn(btdn_max(0, nargs - n), args)
        let args = args.map(c => PpPattern(c))
        let args_missing = args_missing + btdn_max(0, n - nargs)
        let p : BtdnPatRes = Some((ProjLabel(p, args_missing), args))
        match ds {
          Empty => p
          _ => btdn_lambda_pat_res(ds, PpPartial(p))
        }
      }
    }
  }

  go(1, @list.List([ty]), c)
}

///|
/// [Array.map_to_list (fun p -> Pattern p) args @ stack]
fn btdn_push_pattern_args(
  args : Array[@pretyping.ConstrPattern],
  stack : @list.List[BtdnPartialPat],
) -> @list.List[BtdnPartialPat] {
  let mut stack = stack
  for i = args.length() - 1; i >= 0; i = i - 1 {
    stack = stack.prepend(PpPattern(args[i]))
  }
  stack
}

///|
/// [decomp stack p] of [constr_pat_discr]
fn btdn_pat_decomp(
  env : @kernel.Env,
  ts : @kernel.TransparentState?,
  stack : @list.List[BtdnPartialPat],
  p : @pretyping.ConstrPattern,
) -> BtdnPatRes {
  btdn_debug(() => {
    @lib.str("constr_pat_discr.decomp input: ") +
    btdn_pr_lconstr_pattern_env(env, p)
  })
  let out : BtdnPatRes = match p {
    PApp(f, args) =>
      btdn_pat_decomp(env, ts, btdn_push_pattern_args(args, stack), f)
    PProj(p, _) if btdn_evaluable_projection(p.repr, env, ts) => None
    PProj(p, c) => {
      let p = p.canonize()
      Some((ProjLabel(p.repr, 0), stack.prepend(PpPattern(c))))
    }
    PRef(IndRef(_) as ref_) | PRef(ConstructRef(_) as ref_) => {
      let ref_ = ref_.canonize()
      Some((GRLabel(ref_), stack))
    }
    PRef(VarRef(v)) if btdn_evaluable_named(v, env, ts) => None
    PRef(VarRef(_) as ref_) => Some((GRLabel(ref_), stack))
    PRef(ConstRef(c)) if btdn_evaluable_constant(c, env, ts) => None
    PRef(ConstRef(c)) => {
      let c = c.canonize()
      Some(btdn_label_of_opaque_constant(c, stack))
    }
    PVar(v) if btdn_evaluable_named(v, env, ts) => None
    PVar(v) => Some((GRLabel(VarRef(v)), stack))
    PProd(_, d, c) if stack.is_empty() =>
      Some((ProdLabel, @list.List([PpPattern(d), PpPattern(c)])))
    PLambda(_, d, c) if stack.is_empty() =>
      btdn_decomp_lambda_pat(
        env,
        ts,
        (stack, p) => btdn_pat_decomp(env, ts, stack, p),
        d,
        c,
      )
    PSort(_) if stack.is_empty() => Some((SortLabel, @list.List([])))
    PCase(_, _, p, _) | PIf(p, _, _) =>
      match btdn_pat_decomp(env, ts, stack, p) {
        Some((GRLabel(ConstructRef(_)), _)) => None // over-approximating w.r.t. [fMATCH]
        Some(_) as res => Some((CaseLabel, stack.prepend(PpPartial(res))))
        None => None
      }
    _ => None
  }
  btdn_debug(() => {
    @lib.str("constr_pat_discr.decomp output: ") +
    btdn_pr_pat_res(p => btdn_pr_lconstr_pattern_env(env, p), out)
  })
  out
}

///|
/// [constr_pat_discr env ts p]
fn btdn_constr_pat_discr(
  env : @kernel.Env,
  ts : @kernel.TransparentState?,
  p : BtdnPartialPat,
) -> BtdnPatRes {
  // [decomp_partial [] p]
  match p {
    PpPattern(p) => btdn_pat_decomp(env, ts, @list.List([]), p)
    PpPartial(res) => res
  }
}

///|
/// [decomp stack p] of [constr_pat_discr_syntactic]
fn btdn_pat_decomp_syntactic(
  env : @kernel.Env,
  stack : @list.List[BtdnPartialPat],
  p : @pretyping.ConstrPattern,
) -> BtdnPatRes {
  btdn_debug(() => {
    @lib.str("constr_pat_discr_syntactic.decomp input: ") +
    btdn_pr_lconstr_pattern_env(env, p)
  })
  let out : BtdnPatRes = match p {
    PApp(f, args) =>
      btdn_pat_decomp_syntactic(env, btdn_push_pattern_args(args, stack), f)
    PProj(p, c) => {
      let p = p.canonize()
      Some((ProjLabel(p.repr, 0), stack.prepend(PpPattern(c))))
    }
    PRef(IndRef(_) as ref_) | PRef(ConstructRef(_) as ref_) => {
      let ref_ = ref_.canonize()
      Some((GRLabel(ref_), stack))
    }
    PRef(VarRef(_) as ref_) => Some((GRLabel(ref_), stack))
    PRef(ConstRef(c)) => {
      let c = c.canonize()
      Some(btdn_label_of_opaque_constant(c, stack))
    }
    PVar(v) => Some((GRLabel(VarRef(v)), stack))
    PProd(_, d, c) if stack.is_empty() =>
      Some((ProdLabel, @list.List([PpPattern(d), PpPattern(c)])))
    PLambda(_, d, c) if stack.is_empty() =>
      btdn_decomp_lambda_pat(
        env,
        Some(@kernel.transparent_state_full),
        (stack, p) => btdn_pat_decomp_syntactic(env, stack, p),
        d,
        c,
      )
    PSort(_) if stack.is_empty() => Some((SortLabel, @list.List([])))
    PCase(_, _, p, _) | PIf(p, _, _) =>
      Some((CaseLabel, stack.prepend(PpPattern(p))))
    _ => None
  }
  btdn_debug(() => {
    @lib.str("constr_pat_discr_syntactic.decomp output: ") +
    btdn_pr_pat_res(p => btdn_pr_lconstr_pattern_env(env, p), out)
  })
  out
}

///|
/// [constr_pat_discr_syntactic env p]
fn btdn_constr_pat_discr_syntactic(
  env : @kernel.Env,
  p : BtdnPartialPat,
) -> BtdnPatRes {
  // [decomp_partial [] p]
  match p {
    PpPattern(p) => btdn_pat_decomp_syntactic(env, @list.List([]), p)
    PpPartial(res) => res
  }
}

///|
/// [bounded_constr_pat_discr env st (t, depth)]
fn btdn_bounded_constr_pat_discr(
  env : @kernel.Env,
  st : @kernel.TransparentState?,
  td : (BtdnPartialPat, Int32),
) -> (BtdnTermLabel, @list.List[(BtdnPartialPat, Int32)])? {
  let (t, depth) = td
  if depth == 0 {
    None
  } else {
    match btdn_constr_pat_discr(env, st, t) {
      None => None
      Some((c, l)) => Some((c, l.map(c => (c, depth - 1))))
    }
  }
}

///|
/// [bounded_constr_pat_discr_syntactic env (t, depth)]
fn btdn_bounded_constr_pat_discr_syntactic(
  env : @kernel.Env,
  td : (BtdnPartialPat, Int32),
) -> (BtdnTermLabel, @list.List[(BtdnPartialPat, Int32)])? {
  let (t, depth) = td
  if depth == 0 {
    None
  } else {
    match btdn_constr_pat_discr_syntactic(env, t) {
      None => None
      Some((c, l)) => Some((c, l.map(c => (c, depth - 1))))
    }
  }
}

///|
/// [bounded_constr_val_discr ~apx env st sigma (t, depth)]
fn btdn_bounded_constr_val_discr(
  apx : (BtermdnCache, BtermdnSyntactic)?,
  env : @kernel.Env,
  st : @kernel.TransparentState?,
  sigma : @engine.EvarMap,
  td : (BtdnPartialConstr, Int32),
) -> DnLookupRes[(BtdnTermLabel, @list.List[(BtdnPartialConstr, Int32)])] raise {
  let (t, depth) = td
  if depth == 0 {
    Nothing
  } else {
    match btdn_constr_val_discr(apx, env, sigma, st, t) {
      Label((c, l)) => Label((c, l.map(c => (c, depth - 1))))
      Nothing => Nothing
      Everything => Everything
    }
  }
}

// ------------------------------------------------------------------------
// Btermdn.Make(Z)
// ------------------------------------------------------------------------

///|
/// [Btermdn.Make(Z).t]
struct Btermdn[Z] {
  dn : Dn[BtdnTermLabel, Z]
}

///|
/// [Btermdn.Make(Z).pattern] (independent of [Z]).
struct BtermdnPattern {
  pat : DnPattern[BtdnTermLabel]
}

///|
/// [Btermdn.Make(Z).pattern env st pat]
pub fn btermdn_pattern(
  env : @kernel.Env,
  st : @kernel.TransparentState?,
  pat : @pretyping.ConstrPattern,
) -> BtermdnPattern {
  let pat = Dn::pattern(
    td => btdn_bounded_constr_pat_discr(env, st, td),
    (PpPattern(pat), dnet_depth.val),
  )
  { pat, }
}

///|
/// [Btermdn.Make(Z).pattern_syntactic env syn pat]
pub fn btermdn_pattern_syntactic(
  env : @kernel.Env,
  syn : BtermdnSyntactic,
  pat : @pretyping.ConstrPattern,
) -> (BtermdnSyntactic, BtermdnPattern) {
  let syn = Ref(syn)
  let record = (p : (BtdnPartialPat, Int32)) => {
    let r = btdn_bounded_constr_pat_discr_syntactic(env, p)
    match r {
      Some((GRLabel(ConstRef(c)), _)) => {
        syn.val = {
          ..syn.val,
          syn_consts: syn.val.syn_consts.insert(c.canonize()),
        }
        r
      }
      Some((ProjLabel(pr, _), _)) => {
        syn.val = {
          ..syn.val,
          syn_projs: syn.val.syn_projs.insert(pr.canonize()),
        }
        r
      }
      r => r
    }
  }
  let pat = Dn::pattern(record, (PpPattern(pat), dnet_depth.val))
  (syn.val, { pat, })
}

///|
/// [Btermdn.Make(Z).constr_pattern ~approximate env sigma st pat]
pub fn btermdn_constr_pattern(
  approximate~ : BtermdnCache?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  st : @kernel.TransparentState?,
  pat : @kernel.Constr,
) -> BtermdnPattern raise {
  let apx = match approximate {
    None => None
    Some(cache) => Some((cache, btermdn_empty_syntactic))
  }
  let mk = (p : (BtdnPartialConstr, Int32)) => {
    match btdn_bounded_constr_val_discr(apx, env, st, sigma, p) {
      Label(l) => Some(l)
      Everything | Nothing => None
    }
  }
  let pat = Dn::pattern(mk, (PcConstr(pat), dnet_depth.val))
  { pat, }
}

///|
/// [Btermdn.Make(Z).empty]
pub fn[Z] Btermdn::empty() -> Btermdn[Z] {
  { dn: Dn::empty(), }
}

///|
/// [Btermdn.Make(Z).add dn p z]
pub fn[Z : Compare] Btermdn::add(
  self : Btermdn[Z],
  p : BtermdnPattern,
  z : Z,
) -> Btermdn[Z] {
  { dn: self.dn.add(p.pat, z), }
}

///|
/// [Btermdn.Make(Z).rmv dn p z]
pub fn[Z : Compare] Btermdn::rmv(
  self : Btermdn[Z],
  p : BtermdnPattern,
  z : Z,
) -> Btermdn[Z] {
  { dn: self.dn.rmv(p.pat, z), }
}

///|
/// [Btermdn.Make(Z).lookup ~approximate env sigma st dn t]
pub fn[Z] Btermdn::lookup(
  self : Btermdn[Z],
  approximate~ : (BtermdnCache, BtermdnSyntactic)?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  st : @kernel.TransparentState?,
  t : @kernel.Constr,
) -> @list.List[Z] raise {
  self.dn.lookup(
    td => btdn_bounded_constr_val_discr(approximate, env, st, sigma, td),
    (PcConstr(t), dnet_depth.val),
  )
}

///|
fn btdn_max(a : Int32, b : Int32) -> Int32 {
  if a >= b {
    a
  } else {
    b
  }
}

///|
fn btdn_min(a : Int32, b : Int32) -> Int32 {
  if a <= b {
    a
  } else {
    b
  }
}
