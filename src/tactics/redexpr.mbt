// Port of tactics/redexpr.ml (part 1): the interpretation layer of
// reduction expressions (hnf, cbv, ...): user-defined reductions, the
// [Declare Reduction] table, [Opaque]/[Transparent] strategies, the
// evaluation of reduction expressions to reduction functions, and the
// [redexpr] generic argument. Part 2 (redexpr_part2.mbt) has the [Intern]
// and [Interp] submodules.
//
// Deviations:
// * OCaml [Reductionops.reduction_function] / [e_reduction_function] are
//   the aliases [ReductionFunction] (uncurried, raising, as in
//   src/pretyping/tacred.mbt) and [EReductionFunction] (returning the evar
//   map and the term).
// * No VM, no native compiler (see PORTING.md). [cbv_vm] with the VM
//   enabled in the typing flags computes the normal form with
//   [Tacred.compute] (the result of [Vnorm.cbv_vm]; the type of the term,
//   only needed by the VM, is not computed); with the VM disabled it warns
//   and falls back to [compute] as OCaml does. [cbv_native] is upstream's:
//   [Nativenorm.native_norm] (src/pretyping/nativenorm.mbt, the native
//   compiler of src/nativecomp) when the native compiler is enabled, and a
//   warning and [cbv_vm] otherwise (the native compiler is disabled in the
//   typing flags when no WebAssembly engine is installed, see
//   src/sysinit/coqinit.mbt).
// * [User]: the GADT ['l user_red_expr] (indexed by [Genarg.rlevel] /
//   [glevel]) is [UserRedExpr[L]] with [L] = [@pretyping.RLevel] or
//   [@pretyping.GLevel]; its payload is a [@clib.Dyn] injected with a
//   per-level tag of the user reduction. [User.Dyn] is a private
//   [@clib.DynRegistry] (a duplicated name aborts, as [Dyn.create] does);
//   [User.Map] stores erased specs keyed by tag. The record
//   [user_red_spec] has raising closures, except [ured_subst] (substitution
//   functions do not raise, as for [Libobject]). [User.create] / [make] are
//   [RedexprUser::create] / [RedexprUser::make]; [user_red] is
//   [UserRed[R, G]].
// * [Summary.ref] tables are [@sorted_map.SortedMap]s keyed by [String].
// * [List.Smart.map] in [subst_strategy] is a plain map (physical sharing is
//   not observable).
// * [Patternops.subst_pattern] raises, so [subst_red_expr] raises; the
//   substitution function of the [REDUCTION] library object (which cannot
//   raise) aborts on such an error.
// * [anomaly "Unevaluated or_var variable."] raises [@lib.Anomaly].
// * [Unfold [] | Pattern [] -> assert false] is an [abort].
// * Optional [?occs] of [reduction_of_red_expr_val] is [occs?].

///|
/// [Reductionops.reduction_function]
pub type ReductionFunction = (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> @kernel.Constr raise

///|
/// [Reductionops.e_reduction_function]
pub type EReductionFunction = (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> (
  @engine.EvarMap,
  @kernel.Constr,
) raise

///|
let redexpr_warn_vm_disabled : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="vm-compute-disabled",
  category=@lib.CoreCategories::bytecode_compiler(),
  (_ : Unit) => @lib.strbrk(
    "vm_compute disabled at configure time; falling back to cbv.",
  ),
)

///|
/// [cbv_vm]: call by value normalisation function using the virtual
/// machine.
pub fn cbv_vm(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  if env.typing_flags().enable_VM {
    // No VM: [Vnorm.cbv_vm env sigma c ctyp] is the normal form of [c].
    @pretyping.compute(env, sigma, c)
  } else {
    redexpr_warn_vm_disabled.warn(())
    @pretyping.compute(env, sigma, c)
  }
}

///|
/// [Nativeconv.w_native_disabled]
let redexpr_w_native_disabled : @lib.Warning = @nativecomp.w_native_disabled

///|
let redexpr_warn_native_compute_disabled : @lib.WarnMsg[Unit] = @lib.CWarnings::create_in(
  redexpr_w_native_disabled,
  (_ : Unit) => @lib.strbrk(
    "native_compute disabled at configure time; falling back to vm_compute.",
  ),
)

///|
/// [cbv_native]
fn redexpr_cbv_native(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  if env.typing_flags().enable_native_compiler &&
    !@pretyping.native_compute_available() {
    // Not upstream: the native compiler is enabled in the typing flags but
    // this program has no WebAssembly engine (e.g. the tests of the
    // libraries): compute as [vm_compute] does.
    cbv_vm(env, sigma, c)
  } else if env.typing_flags().enable_native_compiler {
    let ctyp = @pretyping.get_type_of(env, sigma, c)
    @pretyping.native_norm(env, sigma, c, ctyp)
  } else {
    redexpr_warn_native_compute_disabled.warn(())
    cbv_vm(env, sigma, c)
  }
}

///|
/// [simplIsCbn]
let redexpr_simpl_is_cbn_getter : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["SimplIsCbn"],
  value=false,
) catch {
  e =>
    abort(
      "Redexpr: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
fn redexpr_simpl_is_cbn() -> Bool {
  (redexpr_simpl_is_cbn_getter.get)()
}

// Strategies ----------------------------------------------------------------

///|
/// [strategy_obj]
pub type StrategyObj = (
  Bool,
  @list.List[(@kernel.OracleLevel, @list.List[@pretyping.EvaluableRef])],
)

///|
fn redexpr_set_strategy_one(
  ref_ : @pretyping.EvaluableRef,
  l : @kernel.OracleLevel,
) -> Unit {
  @library.Global::set_strategy(@pretyping.evaluable_to_kevaluable(ref_), l)
}

///|
fn redexpr_cache_strategy(obj : StrategyObj) -> Unit {
  for lq in obj.1 {
    let (lev, ql) = lq
    for q in ql {
      redexpr_set_strategy_one(q, lev)
    }
  }
}

///|
fn redexpr_subst_strategy(
  subs : @kernel.Substitution,
  obj : StrategyObj,
) -> StrategyObj {
  let (local_, obj) = obj
  (
    local_,
    obj.map(entry => {
      let (k, ql) = entry
      (k, ql.map(q => @pretyping.subst_evaluable_reference(subs, q)))
    }),
  )
}

///|
/// [map_strategy f l]
fn redexpr_map_strategy(
  f : (@pretyping.EvaluableRef) -> @pretyping.EvaluableRef?,
  l : @list.List[(@kernel.OracleLevel, @list.List[@pretyping.EvaluableRef])],
) -> StrategyObj? {
  // List.fold_right, applying [f] from the last element
  let mut l2 : @list.List[
    (@kernel.OracleLevel, @list.List[@pretyping.EvaluableRef]),
  ] = @list.List([])
  for lq in l.rev() {
    let (lev, ql) = lq
    let mut ql2 : @list.List[@pretyping.EvaluableRef] = @list.List([])
    for q in ql.rev() {
      match f(q) {
        Some(q2) => ql2 = ql2.prepend(q2)
        None => ()
      }
    }
    if !ql2.is_empty() {
      l2 = l2.prepend((lev, ql2))
    }
  }
  if l2.is_empty() {
    None
  } else {
    Some((false, l2))
  }
}

///|
fn redexpr_classify_strategy(obj : StrategyObj) -> @library.Substitutivity {
  if obj.0 {
    Dispose
  } else {
    Substitute
  }
}

///|
fn redexpr_disch_ref(
  ref_ : @pretyping.EvaluableRef,
) -> @pretyping.EvaluableRef? {
  match ref_ {
    EvalConstRef(_) => Some(ref_)
    EvalProjectionRef(p) => {
      let p = @library.Global::discharge_proj_repr(p)
      Some(EvalProjectionRef(p))
    }
    EvalVarRef(id) =>
      if @library.Global::is_in_section(VarRef(id)) {
        None
      } else {
        Some(ref_)
      }
  }
}

///|
fn redexpr_discharge_strategy(obj : StrategyObj) -> StrategyObj? {
  let (local_, obj) = obj
  if local_ {
    None
  } else {
    redexpr_map_strategy(redexpr_disch_ref, obj)
  }
}

///|
let redexpr_in_strategy : (StrategyObj) -> @library.Obj = @library.declare_object({
  ..@library.default_object("STRATEGY"),
  cache_function: obj => redexpr_cache_strategy(obj),
  load_function: (_, obj) => redexpr_cache_strategy(obj),
  subst_function: redexpr_subst_strategy,
  discharge_function: obj => redexpr_discharge_strategy(obj),
  classify_function: redexpr_classify_strategy,
})

///|
fn redexpr_check_not_fully_opaque(
  l : @kernel.OracleLevel,
  ref_ : @pretyping.EvaluableRef,
) -> Unit raise {
  match (ref_, l) {
    (EvalConstRef(_), Opaque) => ()
    (EvalConstRef(sp), _) =>
      if @library.Global::env().mem_constant(sp) &&
        @kernel.is_opaque(@library.Global::lookup_constant(sp)) {
        // FIXME (upstream)
        @lib.CErrors::user_err(
          @lib.str("Cannot make") +
          @lib.spc() +
          @library.Nametab::pr_global_env(
            @sorted_set.SortedSet::empty(),
            ConstRef(sp),
          ) +
          @lib.spc() +
          @lib.str("transparent because it was declared opaque."),
        )
      }
    _ => ()
  }
}

///|
/// [set_strategy local str]: sets the expansion strategy of constants. When
/// [local] is true, the effect is non-synchronous (it does not survive
/// section and module closure).
pub fn set_strategy(
  local_ : Bool,
  str : @list.List[(@kernel.OracleLevel, @list.List[@pretyping.EvaluableRef])],
) -> Unit raise {
  for lr in str {
    let (l, refs) = lr
    for r in refs {
      redexpr_check_not_fully_opaque(l, r)
    }
  }
  @library.Lib::add_leaf(redexpr_in_strategy((local_, str)))
}

// User-defined reductions -----------------------------------------------------

///|
/// [User.user_red_spec]
pub(all) struct UserRedSpec[R, G] {
  ured_intern : (@interp.LtacSign, R) -> G raise
  ured_subst : (@kernel.Substitution, G) -> G
  ured_eval : (G) -> (EReductionFunction, @kernel.CastKind) raise
  ured_rprint : (@kernel.Env, @engine.EvarMap, R) -> @lib.Pp raise
  ured_gprint : (@kernel.Env, @engine.EvarMap, G) -> @lib.Pp raise
}

///|
/// [User.user_red]: a user-defined reduction, indexed by the kinds of
/// payload it contains at the raw and glob levels.
pub struct UserRed[R, G] {
  priv tag : @clib.DynTag[(R, G)]
  priv rtag : @clib.DynTag[R]
}

///|
/// ['l user_red_expr]: [L] is [@pretyping.RLevel] ([RawRed]) or
/// [@pretyping.GLevel] ([GlbRed]).
pub struct UserRedExpr[L] {
  priv tag : Int
  priv v : @clib.Dyn

}

///|
/// The erased [Spec] of a user reduction, working on the payloads.
priv struct RedexprUserSpecAny {
  intern : (@interp.LtacSign, @clib.Dyn) -> @clib.Dyn raise
  subst : (@kernel.Substitution, @clib.Dyn) -> @clib.Dyn
  eval : (@clib.Dyn) -> (EReductionFunction, @kernel.CastKind) raise
  rprint : (@kernel.Env, @engine.EvarMap, @clib.Dyn) -> @lib.Pp raise
  gprint : (@kernel.Env, @engine.EvarMap, @clib.Dyn) -> @lib.Pp raise
}

///|
/// [User.Dyn]
let redexpr_user_dyn : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// Tags of the raw and glob payloads of the user reductions.
let redexpr_user_level_dyn : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// [User.map]
let redexpr_user_map : Map[Int, RedexprUserSpecAny] = Map([])

///|
/// Namespace of OCaml's [Redexpr.User].
pub enum RedexprUser {}

///|
/// [User.create name red]: creates a new user-defined reduction.
pub fn[R : @clib.VoCodec, G : @clib.VoCodec] RedexprUser::create(
  name : String,
  red : UserRedSpec[R, G],
) -> UserRed[R, G] {
  let tag : @clib.DynTag[(R, G)] = redexpr_user_dyn.create(name) catch {
    _ => abort("Dynamic tag collision: " + name)
  }
  let rtag : @clib.DynTag[R] = redexpr_user_level_dyn.create(name + "(raw)") catch {
    _ => abort("Dynamic tag collision: " + name)
  }
  let gtag : @clib.DynTag[G] = redexpr_user_level_dyn.create(name + "(glb)") catch {
    _ => abort("Dynamic tag collision: " + name)
  }
  let prj_r = (d : @clib.Dyn) => match d.prj(rtag) {
    Some(x) => x
    None => abort("Redexpr.User: ill-typed raw payload")
  }
  let prj_g = (d : @clib.Dyn) => match d.prj(gtag) {
    Some(x) => x
    None => abort("Redexpr.User: ill-typed glob payload")
  }
  let spec : RedexprUserSpecAny = {
    intern: (ist, d) => @clib.Dyn::inj((red.ured_intern)(ist, prj_r(d)), gtag),
    subst: (s, d) => @clib.Dyn::inj((red.ured_subst)(s, prj_g(d)), gtag),
    eval: d => (red.ured_eval)(prj_g(d)),
    rprint: (env, sigma, d) => (red.ured_rprint)(env, sigma, prj_r(d)),
    gprint: (env, sigma, d) => (red.ured_gprint)(env, sigma, prj_g(d)),
  }
  redexpr_user_map[tag.id()] = spec
  redexpr_user_names[tag.id()] = name
  redexpr_user_codecs.register(rtag)
  redexpr_user_codecs.register(gtag)
  { tag, rtag }
}

///|
/// The names of the user reductions, by tag id.
let redexpr_user_names : Map[Int, String] = Map([])

///|
/// The codecs of the raw and glob payloads of the user reductions (a
/// [Declare Reduction] may store one in a compiled library).
let redexpr_user_codecs : @clib.VoDynCodecs = @clib.VoDynCodecs::new(
  "user reduction",
)

///|
pub impl[L : @pretyping.GenLevel] @clib.VoCodec for UserRedExpr[L] with vo_encode(
  self,
  w,
) {
  match redexpr_user_names.get(self.tag) {
    Some(name) => w.string(name)
    None => abort("Redexpr.User: unknown user reduction")
  }
  redexpr_user_codecs.encode(self.v, w)
}

///|
pub impl[L : @pretyping.GenLevel] @clib.VoCodec for UserRedExpr[L] with vo_decode(
  r,
) {
  let name = r.string()
  let tag = match redexpr_user_dyn.name(name) {
    Some(id) => id
    None => raise @clib.VoDecodeError("unknown user reduction " + name)
  }
  // the payload is of this reduction, at level [L]
  let v = redexpr_user_codecs.decode_expected(
    r,
    name + "(" + L::level_name() + ")",
  )
  { tag, v }
}

///|
/// [User.make tag v]: injects the required data into a user reduction
/// expression.
pub fn[R, G] RedexprUser::make(
  tag : UserRed[R, G],
  v : R,
) -> UserRedExpr[@pretyping.RLevel] {
  { tag: tag.tag.id(), v: @clib.Dyn::inj(v, tag.rtag) }
}

///|
/// [User.get tag]
fn redexpr_user_get(tag : Int) -> RedexprUserSpecAny {
  match redexpr_user_map.get(tag) {
    Some(d) => d
    None => abort("Not_found: Redexpr.User.get")
  }
}

///|
/// [raw_red_expr]
pub type RawRedExpr = RawRedExprGen[UserRedExpr[@pretyping.RLevel]]

///|
/// [glob_red_expr]
pub type GlobRedExpr = GlobRedExprGen[UserRedExpr[@pretyping.GLevel]]

///|
/// [red_expr]
pub type RedExpr = RedExprGen[
  @kernel.Constr,
  @pretyping.EvaluableRef,
  @pretyping.ConstrPattern,
  Int,
  UserRedExpr[@pretyping.GLevel],
]

///|
/// [red_expr_val]
pub type RedExprVal = RedExprGen0[
  @kernel.Constr,
  @pretyping.EvaluableRef,
  @pretyping.ConstrPattern,
  Int,
  (Strength, @kernel.Reds),
  UserRedExpr[@pretyping.GLevel],
]

///|
/// [intern_user_red_expr ist usr]
fn redexpr_intern_user_red_expr(
  ist : @interp.LtacSign,
  usr : UserRedExpr[@pretyping.RLevel],
) -> UserRedExpr[@pretyping.GLevel] raise {
  let decl = redexpr_user_get(usr.tag)
  { tag: usr.tag, v: (decl.intern)(ist, usr.v) }
}

///|
/// [subst_user_red_expr subst usr]
pub fn subst_user_red_expr(
  subst : @kernel.Substitution,
  usr : UserRedExpr[@pretyping.GLevel],
) -> UserRedExpr[@pretyping.GLevel] {
  let decl = redexpr_user_get(usr.tag)
  { tag: usr.tag, v: (decl.subst)(subst, usr.v) }
}

///|
/// [eval_user_red_expr usr]
pub fn eval_user_red_expr(
  usr : UserRedExpr[@pretyping.GLevel],
) -> (EReductionFunction, @kernel.CastKind) raise {
  let decl = redexpr_user_get(usr.tag)
  (decl.eval)(usr.v)
}

///|
/// [pr_raw_user_red_expr env sigma usr]
pub fn pr_raw_user_red_expr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  usr : UserRedExpr[@pretyping.RLevel],
) -> @lib.Pp raise {
  let decl = redexpr_user_get(usr.tag)
  (decl.rprint)(env, sigma, usr.v)
}

///|
/// [pr_glob_user_red_expr env sigma usr]
pub fn pr_glob_user_red_expr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  usr : UserRedExpr[@pretyping.GLevel],
) -> @lib.Pp raise {
  let decl = redexpr_user_get(usr.tag)
  (decl.gprint)(env, sigma, usr.v)
}

// Reduction flags -------------------------------------------------------------

///|
/// [make_flag_constant env e]
fn redexpr_make_flag_constant(
  env : @kernel.Env,
  e : @pretyping.EvaluableRef,
) -> Array[@kernel.RedKind] {
  match e {
    EvalVarRef(id) => [@kernel.RedKind::VAR(id)]
    EvalConstRef(sp) =>
      match @pretyping.PrimitiveProjections::find_opt(sp) {
        None => [@kernel.RedKind::CONST(sp)]
        Some(p) => [@kernel.RedKind::CONST(sp), @kernel.RedKind::PROJ(p)]
      }
    EvalProjectionRef(p) =>
      [
        @kernel.RedKind::PROJ(p),
        @kernel.RedKind::CONST(env.projection_repr_constant(p)),
      ]
  }
}

///|
/// [make_flag env f]
fn redexpr_make_flag(
  env : @kernel.Env,
  f : GlobRedFlag[@pretyping.EvaluableRef],
) -> (Strength, @kernel.Reds) {
  let red = @kernel.no_red
  let red = if f.r_beta { red.add(@kernel.fBETA) } else { red }
  let red = if f.r_match { red.add(@kernel.fMATCH) } else { red }
  let red = if f.r_fix { red.add(@kernel.fFIX) } else { red }
  let red = if f.r_cofix { red.add(@kernel.fCOFIX) } else { red }
  let red = if f.r_zeta { red.add(@kernel.fZETA) } else { red }
  let red = if f.r_delta {
    // All but rConst
    let red = red.add(@kernel.fDELTA)
    let mut red = red.add_transparent(env.oracle().get_transp_state())
    for v in f.r_const.rev() {
      red = red.sub_list(redexpr_make_flag_constant(env, v))
    }
    red
  } else {
    // Only rConst
    let mut red = red.add(@kernel.fDELTA)
    for v in f.r_const.rev() {
      red = red.add_list(redexpr_make_flag_constant(env, v))
    }
    red
  }
  (f.r_strength, red)
}

// Custom reductions -----------------------------------------------------------

///|
/// Table of custom reduction functions, not synchronized, filled via ML
/// calls to [declare_reduction].
let redexpr_reduction_tab : Ref[@sorted_map.SortedMap[String, ReductionFunction]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// Table of custom reduction expressions, synchronized, filled by the
/// command [Declare Reduction].
let redexpr_red_expr_tab : Ref[@sorted_map.SortedMap[String, RedExpr]] = @library.Summary::ref_(
  name="Declare Reduction",
  @sorted_map.SortedMap::empty(),
)

///|
/// [declare_reduction s f]: adds a custom reduction (function to be used at
/// the ML level). The effect is permanent.
pub fn declare_reduction(
  s : String,
  f : ReductionFunction,
) -> Unit raise @lib.UserError {
  if redexpr_reduction_tab.val.contains(s) ||
    redexpr_red_expr_tab.val.contains(s) {
    @lib.CErrors::user_err(
      @lib.str("There is already a reduction expression of name ") +
      @lib.str(s) +
      @lib.str("."),
    )
  } else {
    redexpr_reduction_tab.val = redexpr_reduction_tab.val.insert(s, f)
  }
}

///|
fn redexpr_check_custom(e : RedExpr) -> Unit raise @lib.UserError {
  match e {
    ExtraRedExpr(s) =>
      if !(
          redexpr_reduction_tab.val.contains(s) ||
          redexpr_red_expr_tab.val.contains(s)
        ) {
        @lib.CErrors::user_err(
          @lib.str("Reference to undefined reduction expression ") +
          @lib.str(s) +
          @lib.str("."),
        )
      }
    _ => ()
  }
}

///|
fn redexpr_decl_red_expr(s : String, e : RedExpr) -> Unit raise @lib.UserError {
  if redexpr_reduction_tab.val.contains(s) ||
    redexpr_red_expr_tab.val.contains(s) {
    @lib.CErrors::user_err(
      @lib.str("There is already a reduction expression of name ") +
      @lib.str(s) +
      @lib.str("."),
    )
  } else {
    redexpr_check_custom(e)
    redexpr_red_expr_tab.val = redexpr_red_expr_tab.val.insert(s, e)
  }
}

// Occurrences -------------------------------------------------------------------

///|
fn redexpr_out_arg(x : @pretyping.OrVar[Int]) -> Int raise @lib.Anomaly {
  match x {
    ArgVar(_) =>
      @lib.CErrors::anomaly(@lib.str("Unevaluated or_var variable."))
    ArgArg(x) => x
  }
}

///|
fn redexpr_check_occurrences(
  occs : @pretyping.Occurrences,
) -> @pretyping.Occurrences raise @lib.UserError {
  match occs {
    OnlyOccurrences(More(n, ..) as nl) if n < 0 =>
      AllOccurrencesBut(nl.map(n => n.abs()))
    OnlyOccurrences(nl) if nl.any(n => n < 0) =>
      @lib.CErrors::user_err(@lib.str("Illegal negative occurrence number."))
    OnlyOccurrences(_)
    | AllOccurrencesBut(_)
    | NoOccurrences
    | AllOccurrences
    | AtLeastOneOccurrence => occs
  }
}

///|
/// [out_occurrences occs]
pub fn out_occurrences(
  occs : @pretyping.OccurrencesExpr,
) -> @pretyping.Occurrences raise {
  let occs = @pretyping.occurrences_map(
    (l : @list.List[@pretyping.OrVar[Int]]) => l.map(redexpr_out_arg),
    occs,
  )
  redexpr_check_occurrences(occs)
}

///|
/// [out_with_occurrences (occs, c)]
pub fn[A] out_with_occurrences(
  oc : @pretyping.WithOccurrencesExpr[A],
) -> @pretyping.WithOccurrences[A] raise {
  (out_occurrences(oc.0), oc.1)
}

// Reduction functions ---------------------------------------------------------

///|
/// [e_red f env evm c]
fn redexpr_e_red(f : ReductionFunction) -> EReductionFunction {
  (env, evm, c) => (evm, f(env, evm, c))
}

///|
/// [contextualize f o]
fn redexpr_contextualize(
  f : ReductionFunction,
  o : RedContext[@pretyping.EvaluableRef, @pretyping.ConstrPattern, Int],
) -> EReductionFunction raise {
  match o {
    Some((occs, c)) => {
      let l = redexpr_check_occurrences(occs)
      (env, sigma, r) => {
        let (b, c) : (Bool, @pretyping.ConstrPattern) = match c {
          Inl(r) => (true, PRef(@pretyping.global_of_evaluable_reference(env, r)))
          Inr(c) => (false, c)
        }
        (sigma, @pretyping.contextually(b, (l, c), _ => f)(env, sigma, r))
      }
    }
    None => redexpr_e_red(f)
  }
}

///|
let redexpr_warn_simpl_unfolding_modifiers : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="simpl-unfolding-modifiers",
  category=@lib.CoreCategories::tactics(),
  (_ : Unit) => @lib.strbrk(
    "The legacy simpl ignores constant unfolding modifiers.",
  ),
)

///|
/// [eval_red_expr env e]
pub fn eval_red_expr(env : @kernel.Env, e : RedExpr) -> RedExprVal raise {
  match e {
    Simpl(f, o) => {
      if !(redexpr_simpl_is_cbn() || f.r_const.is_empty()) {
        redexpr_warn_simpl_unfolding_modifiers.warn(())
      }
      let f = if redexpr_simpl_is_cbn() {
        redexpr_make_flag(env, f)
      } else {
        (f.r_strength, @kernel.red_all) // dummy
      }
      Simpl(f, o)
    }
    Cbv(f) => Cbv(redexpr_make_flag(env, f))
    Cbn(f) => Cbn(redexpr_make_flag(env, f))
    Lazy(f) => Lazy(redexpr_make_flag(env, f))
    ExtraRedExpr(s) =>
      match redexpr_red_expr_tab.val.get(s) {
        Some(e) => eval_red_expr(env, e)
        None => ExtraRedExpr(s) // delay to runtime interpretation
      }
    Red => Red
    Hnf => Hnf
    Unfold(l) => Unfold(l)
    Fold(l) => Fold(l)
    Pattern(l) => Pattern(l)
    CbvVm(o) => CbvVm(o)
    CbvNative(o) => CbvNative(o)
    UserRed(u) => UserRed(u)
  }
}

///|
fn redexpr_red_product_exn(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  match @pretyping.red_product(env, sigma, c) {
    None => @lib.CErrors::user_err(@lib.str("No head constant to reduce."))
    Some(c) => c
  }
}

///|
fn redexpr_pattern_occs(
  occs : @list.List[(@pretyping.Occurrences, @kernel.Constr)],
) -> EReductionFunction {
  let f = @pretyping.pattern_occs(occs)
  (env, sigma, c) => match f(env, sigma, c) {
    NoChange => (sigma, c)
    Changed((sigma, c)) => (sigma, c)
  }
}

///|
/// The first [reduction_of_red_expr_val] of redexpr.ml (without
/// occurrences).
fn redexpr_reduction_of_red_expr_val0(
  e : RedExprVal,
) -> (EReductionFunction, @kernel.CastKind) raise {
  match e {
    Red => (redexpr_e_red(redexpr_red_product_exn), DEFAULTcast)
    Hnf =>
      (
        redexpr_e_red((env, sigma, c) => @pretyping.hnf_constr(env, sigma, c)),
        DEFAULTcast,
      )
    Simpl((w, f), o) => {
      let am : ReductionFunction = match (w, redexpr_simpl_is_cbn()) {
        (Norm, true) => (env, sigma, c) => norm_cbn(f, env, sigma, c)
        (Norm, false) => (env, sigma, c) => @pretyping.simpl(env, sigma, c)
        (Head, true) => (env, sigma, c) => whd_cbn(f, env, sigma, c)
        (Head, false) => (env, sigma, c) => @pretyping.whd_simpl(env, sigma, c)
      }
      (redexpr_contextualize(am, o), DEFAULTcast)
    }
    Cbv((Norm, f)) =>
      (
        redexpr_e_red((env, sigma, c) => @pretyping.cbv_norm_flags(
          f,
          strong=true,
          env,
          sigma,
          c,
        )),
        DEFAULTcast,
      )
    Cbv((Head, f)) =>
      (
        redexpr_e_red((env, sigma, c) => @pretyping.cbv_norm_flags(
          f,
          strong=false,
          env,
          sigma,
          c,
        )),
        DEFAULTcast,
      )
    Cbn((w, f)) => {
      let cbn : ReductionFunction = match w {
        Norm => (env, sigma, c) => norm_cbn(f, env, sigma, c)
        Head => (env, sigma, c) => whd_cbn(f, env, sigma, c)
      }
      (redexpr_e_red(cbn), DEFAULTcast)
    }
    Lazy((w, f)) => {
      let redf : ReductionFunction = match w {
        Norm => (env, sigma, c) => @pretyping.clos_norm_flags(f, env, sigma, c)
        Head => (env, sigma, c) => @pretyping.clos_whd_flags(f, env, sigma, c)
      }
      (redexpr_e_red(redf), DEFAULTcast)
    }
    Unfold(ubinds) => {
      let ubinds = ubinds.map(x => (redexpr_check_occurrences(x.0), x.1))
      (
        redexpr_e_red((env, sigma, c) => @pretyping.unfoldn(
          ubinds, env, sigma, c,
        )),
        DEFAULTcast,
      )
    }
    Fold(cl) =>
      (
        redexpr_e_red((env, sigma, c) => @pretyping.fold_commands(
          cl, env, sigma, c,
        )),
        DEFAULTcast,
      )
    Pattern(lp) => {
      let lp = lp.map(x => (redexpr_check_occurrences(x.0), x.1))
      (redexpr_pattern_occs(lp), DEFAULTcast)
    }
    ExtraRedExpr(s) =>
      match redexpr_reduction_tab.val.get(s) {
        Some(f) => (redexpr_e_red(f), DEFAULTcast)
        None =>
          @lib.CErrors::user_err(
            @lib.str("Unknown user-defined reduction \"") +
            @lib.str(s) +
            @lib.str("\"."),
          )
      }
    CbvVm(o) => (redexpr_contextualize(cbv_vm, o), VMcast)
    CbvNative(o) => (redexpr_contextualize(redexpr_cbv_native, o), NATIVEcast)
    UserRed(usr) => eval_user_red_expr(usr)
  }
}

///|
/// [reduction_of_red_expr env r]: composition of the (occurrence-free)
/// [reduction_of_red_expr_val] with [eval_red_expr].
pub fn reduction_of_red_expr(
  env : @kernel.Env,
  r : RedExpr,
) -> (EReductionFunction, @kernel.CastKind) raise {
  redexpr_reduction_of_red_expr_val0(eval_red_expr(env, r))
}

// Possibly equip a reduction with the occurrences mentioned in an occurrence
// clause

///|
fn[A] redexpr_error_illegal_clause() -> A raise @lib.UserError {
  @lib.CErrors::user_err(
    @lib.str("\"at\" clause not supported in presence of an occurrence clause."),
  )
}

///|
fn[A] redexpr_error_multiple_patterns() -> A raise @lib.UserError {
  @lib.CErrors::user_err(
    @lib.str(
      "\"at\" clause in occurences not supported with multiple patterns or references.",
    ),
  )
}

///|
fn[A] redexpr_error_illegal_non_atomic_clause() -> A raise @lib.UserError {
  @lib.CErrors::user_err(
    @lib.str(
      "\"at\" clause not supported in presence of a non atomic \"in\" clause.",
    ),
  )
}

///|
fn[A] redexpr_error_at_in_occurrences_not_supported() -> A raise @lib.UserError {
  @lib.CErrors::user_err(
    @lib.str("\"at\" clause not supported for this reduction tactic."),
  )
}

///|
fn redexpr_has_at_clause(redexp : RedExprVal) -> Bool {
  match redexp {
    Unfold(l) => l.any(x => !(x.0 is AllOccurrences))
    Pattern(l) => l.any(x => !(x.0 is AllOccurrences))
    Simpl(_, Some((occl, _))) => !(occl is AllOccurrences)
    _ => false
  }
}

///|
fn redexpr_bind_red_expr_occurrences(
  occs : @pretyping.Occurrences,
  nbcl : Int,
  redexp : RedExprVal,
) -> RedExprVal raise @lib.UserError {
  if occs is AllOccurrences {
    if nbcl > 1 && redexpr_has_at_clause(redexp) {
      redexpr_error_illegal_non_atomic_clause()
    } else {
      redexp
    }
  } else {
    match redexp {
      Unfold(More(_, tail=More(_, ..))) => redexpr_error_multiple_patterns()
      Unfold(More((occl, c), tail=Empty)) =>
        if !(occl is AllOccurrences) {
          redexpr_error_illegal_clause()
        } else {
          Unfold(@list.singleton((occs, c)))
        }
      Pattern(More(_, tail=More(_, ..))) => redexpr_error_multiple_patterns()
      Pattern(More((occl, c), tail=Empty)) =>
        if !(occl is AllOccurrences) {
          redexpr_error_illegal_clause()
        } else {
          Pattern(@list.singleton((occs, c)))
        }
      Simpl(f, Some((occl, c))) =>
        if !(occl is AllOccurrences) {
          redexpr_error_illegal_clause()
        } else {
          Simpl(f, Some((occs, c)))
        }
      CbvVm(Some((occl, c))) =>
        if !(occl is AllOccurrences) {
          redexpr_error_illegal_clause()
        } else {
          CbvVm(Some((occs, c)))
        }
      CbvNative(Some((occl, c))) =>
        if !(occl is AllOccurrences) {
          redexpr_error_illegal_clause()
        } else {
          CbvNative(Some((occs, c)))
        }
      Red
      | Hnf
      | Cbv(_)
      | Lazy(_)
      | Cbn(_)
      | ExtraRedExpr(_)
      | Fold(_)
      | Simpl(_, None)
      | CbvVm(None)
      | CbvNative(None)
      | UserRed(_) => redexpr_error_at_in_occurrences_not_supported()
      Unfold(Empty) | Pattern(Empty) =>
        abort("Assert_failure: Redexpr.bind_red_expr_occurrences")
    }
  }
}

///|
/// [reduction_of_red_expr_val ?occs r]: [occs] is the occurrence clause and
/// the number of clauses it applies to.
pub fn reduction_of_red_expr_val(
  occs? : (@pretyping.Occurrences, Int),
  r : RedExprVal,
) -> (EReductionFunction, @kernel.CastKind) raise {
  let r = match occs {
    None => r
    Some((occs, nbcl)) => redexpr_bind_red_expr_occurrences(occs, nbcl, r)
  }
  redexpr_reduction_of_red_expr_val0(r)
}

// Substitution and the REDUCTION object ---------------------------------------

///|
fn redexpr_subst_mps(
  subst : @kernel.Substitution,
  c : @kernel.Constr,
) -> @kernel.Constr {
  @engine.of_constr(
    @kernel.subst_mps(subst, @engine.Unsafe::to_constr(c)),
  )
}

///|
/// [subst_red_expr sub c]: performs the substitution [sub] on all kernel
/// names appearing in [c].
pub fn subst_red_expr(
  subs : @kernel.Substitution,
  e : RedExpr,
) -> RedExpr raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let f : (@kernel.Constr) -> @kernel.Constr raise = c => redexpr_subst_mps(
    subs, c,
  )
  map_red_expr_gen(
    f,
    r => @pretyping.subst_evaluable_reference(subs, r),
    p => @pretyping.subst_pattern(env, sigma, subs, p),
    u => subst_user_red_expr(subs, u),
    e,
  )
}

///|
let redexpr_in_reduction : ((Bool, String, RedExpr)) -> @library.Obj = @library.declare_object({
  ..@library.default_object("REDUCTION"),
  cache_function: o => redexpr_decl_red_expr(o.1, o.2),
  load_function: (_, o) => redexpr_decl_red_expr(o.1, o.2),
  subst_function: (subs, o) => {
    let (b, s, e) = o
    let e = subst_red_expr(subs, e) catch {
      err =>
        abort(
          "Redexpr: substitution of a reduction expression failed: " +
          @lib.string_of_ppcmds(@lib.CErrors::print(err)),
        )
    }
    (b, s, e)
  },
  classify_function: o => if o.0 { Dispose } else { Substitute },
})

///|
/// [declare_red_expr locality s expr]: adds a custom reduction (function to
/// be called by a vernac command). The boolean flag is the locality.
pub fn declare_red_expr(
  locality : Bool,
  s : String,
  expr : RedExpr,
) -> Unit raise {
  @library.Lib::add_leaf(redexpr_in_reduction((locality, s, expr)))
}

///|
/// [make0 ?dyn name]
fn[R : @clib.VoCodec, G : @clib.VoCodec, T] redexpr_make0(
  dyn_? : @pretyping.ValTag[T],
  name : String,
) -> @pretyping.GenargType[R, G, T] {
  let wit : @pretyping.GenargType[R, G, T] = @pretyping.Genarg::make0(name)
  @pretyping.Geninterp::register_val0(wit, dyn_)
  wit
}

///|
/// [wit_red_expr]
pub let wit_red_expr : @pretyping.GenargType[RawRedExpr, GlobRedExpr, RedExpr] = redexpr_make0(
  "redexpr",
)
