// Port of pretyping/reductionops.ml (reduction effects, ReductionBehaviour,
// the Stack, the reduction machines [whd_state_gen] / [local_whd_state_gen]
// and the [whd_*] functions built on them).
//
// The conversion functions, [Infer], the special-purpose reductions
// ([hnf_prod_app], [whd_decompose_*], ...) and
// [whd_betaiota_deltazeta_for_iota_state] are in reductionops_conv.mbt.
//
// Deviations:
// * [Reductionops.Stack] is a set of top-level functions [stack_*] on the
//   type [Stack] (an alias of [@list.List[StackMember]]); the members
//   [App] / [Case] / [Proj] / [Fix] / [Primitive] are [SApp] / [SCase] /
//   [SProj] / [SFix] / [SPrimitive] (the kernel [Constr] constructors have
//   the same names). An [app_node] [(i, a, j)] is [SApp(i, a, j)];
//   [case_stk] is the struct [CaseStk] ([mkCaseStk] is [mk_case_stk]).
// * [Stack.nth] returns an option; where the machine uses it ([Not_found]
//   on an ill-typed projection of a constructor), [whd_state_gen] /
//   [local_whd_state_gen] raise [@library.NotFound] as OCaml does, and
//   [Stack.tail] raises [@clib.InvalidArgument]. So do the unbound [Rel] /
//   [Var] lookups of [whd_state_gen] ([Not_found]) and the length checks of
//   [Stack.fold2] and of the rewrite-rule matcher ([Invalid_argument]): the
//   [whd_*] functions raise. The matcher functions raise
//   [PatternFailure] or these errors; their callers catch only
//   [PatternFailure], as in OCaml.
// * [debug_RAKAM] is created with [CDebug.create_full] so that the flag
//   can be tested before building the (allocating) printing closure of a
//   state on the hot paths ([debug_RAKAM_is_set], not in upstream).
// * [reduction_effect_hook] takes a thunk instead of a [Lazy.t].
// * [ReductionBehaviour.t] is [ReductionBehaviour]; [ReductionBehaviour.Db]
//   is [ReductionBehaviourDb]; [Cpred.t] is [@kernel.Pred[KerName]] (on
//   canonical names) and [QConstant.Map] a sorted map on canonized
//   constants.
// * The [whd_*] reduction functions take [metas?] last (OCaml: first).
// * The [?metas] parameter of [whd_const] / [whd_delta] etc. is kept where
//   OCaml exposes it.

///|
/// [Elimconst]
pub(all) suberror Elimconst

///|
/// [PatternFailure]: raised by the rewrite-rule matcher.
pub(all) suberror PatternFailure

///|
/// OCaml's [Invalid_argument msg] is [@clib.InvalidArgument] (re-exported
/// here as a type; build and match it as [@clib.InvalidArgument(msg)]).
pub using @clib {type InvalidArgument}

///|
/// [AnomalyInConversion]
pub(all) suberror AnomalyInConversion {
  AnomalyInConversion(Error)
}

///|
fn init_reductionops() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      AnomalyInConversion(e) =>
        Some(
          @lib.str("Conversion test raised an anomaly:") +
          @lib.spc() +
          @lib.CErrors::print(e),
        )
      _ => None
    }
  })
}

///|
/// [meta_handler]
pub(all) struct MetaHandler {
  meta_value : (Int32) -> @kernel.Constr?
}

///|
fn safe_meta_value(metas : MetaHandler?, ev : Int32) -> @kernel.Constr? {
  match metas {
    None => None
    Some(f) => (f.meta_value)(ev)
  }
}

///|
/// [CDebug.create_full ~name:"RAKAM" ()]: the flag and printer of
/// [debug_RAKAM].
let reductionops_debug_RAKAM : (@lib.CDebugFlag, @lib.CDebugT) = @lib.CDebug::create_full(
  name="RAKAM",
) catch {
  _ => abort("CDebug.create RAKAM")
}

///|
/// [debug_RAKAM]
pub fn debug_RAKAM(pp : () -> @lib.Pp raise) -> Unit raise {
  (reductionops_debug_RAKAM.1)(pp)
}

///|
/// Not in upstream: whether [debug_RAKAM] prints, to skip building the
/// printing closure on the hot paths.
pub fn debug_RAKAM_is_set() -> Bool {
  @lib.CDebug::get_flag(reductionops_debug_RAKAM.0)
}

// Reduction effects ---------------------------------------------------------

///|
/// Table binding a constant to an effect.
let constant_effect_table : Ref[@sorted_map.SortedMap[@kernel.Constant, String]] = @library.Summary::ref_(
  name="reduction-side-effect",
  @sorted_map.SortedMap::empty(),
)

///|
/// Table binding function keys to effective functions.
let effect_table : Map[
  String,
  (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> Unit,
] = Map([])

///|
/// [reduction_effect_hook env sigma con c]: apply the effect associated to
/// [con] (if any) on the term computed by [c].
pub fn reduction_effect_hook(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  con : @kernel.Constant,
  c : () -> @kernel.Constr,
) -> Unit {
  guard constant_effect_table.val.get(con) is Some(funkey) else { return }
  guard effect_table.get(funkey) is Some(effect_function) else { return }
  effect_function(env, sigma, c())
}

///|
fn cache_reduction_effect(cf : (@kernel.Constant, String)) -> Unit {
  constant_effect_table.val = constant_effect_table.val.insert(cf.0, cf.1)
}

///|
fn subst_reduction_effect(
  subst : @kernel.Substitution,
  cf : (@kernel.Constant, String),
) -> (@kernel.Constant, String) {
  (@kernel.subst_constant(subst, cf.0), cf.1)
}

///|
let in_reduction_effect : ((@library.Locality, (@kernel.Constant, String))) -> @clib.Dyn = @library.declare_object(
  @library.object_with_locality(
    "REDUCTION-EFFECT",
    cache=cf => cache_reduction_effect(cf),
    subst=Some(subst_reduction_effect),
    discharge=x => x,
  ),
)

///|
/// [declare_reduction_effect funkey f]
pub fn declare_reduction_effect(
  funkey : String,
  f : (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> Unit,
) -> Unit {
  if effect_table.contains(funkey) {
    abort("Anomaly: Cannot redeclare effect function \"\{funkey}\".")
  }
  effect_table[funkey] = f
}

///|
/// [set_reduction_effect local cst funkey]
pub fn set_reduction_effect(
  local_ : @library.Locality,
  x : @kernel.Constant,
  funkey : String,
) -> Unit raise {
  @library.Lib::add_leaf(in_reduction_effect((local_, (x, funkey))))
}

// ReductionBehaviour --------------------------------------------------------

///|
/// [ReductionBehaviour.when_flags]
#derive(Eq, Debug)
pub(all) struct WhenFlags {
  recargs : @list.List[Int32]
  nargs : Int32?
}

///|
/// [ReductionBehaviour.t]
#derive(Eq, Debug)
pub(all) enum ReductionBehaviour {
  NeverUnfold
  UnfoldWhen(WhenFlags)
  UnfoldWhenNoMatch(WhenFlags)
}

///|
fn more_args_when(k : Int32, w : WhenFlags) -> WhenFlags {
  { nargs: w.nargs.map(n => n + k), recargs: w.recargs.map(n => n + k), }
}

///|
fn more_args(k : Int32, b : ReductionBehaviour) -> ReductionBehaviour {
  match b {
    NeverUnfold => NeverUnfold
    UnfoldWhen(x) => UnfoldWhen(more_args_when(k, x))
    UnfoldWhenNoMatch(x) => UnfoldWhenNoMatch(more_args_when(k, x))
  }
}

///|
/// [ReductionBehaviour.Db.t]: the set of [NeverUnfold] constants and the
/// other behaviours.
pub(all) struct ReductionBehaviourDb {
  /// OCaml: a [Cpred] (canonical names)
  never : @kernel.Pred[@kernel.KerName]
  /// OCaml: a [QConstant.Map] (canonized keys)
  tbl : @sorted_map.SortedMap[@kernel.Constant, ReductionBehaviour]
}

///|
let red_behaviour_table : Ref[ReductionBehaviourDb] = @library.Summary::ref_(
  name="reductionbehaviour",
  { never: @kernel.Pred::empty(), tbl: @sorted_map.SortedMap::empty(), },
)

///|
fn red_behaviour_load(
  _i : Int32,
  o : (Bool, (@kernel.Constant, ReductionBehaviour?)),
) -> Unit {
  let (r, b) = o.1
  let { never, tbl, } = red_behaviour_table.val
  // [never] is a [Cpred] (canonical names), [tbl] a [QConstant.Map]
  // (canonized keys)
  let rc = r.canonical
  let r = r.canonize()
  red_behaviour_table.val = match b {
    None => { never: never.remove(rc), tbl: tbl.remove(r), }
    Some(NeverUnfold) => { never: never.add(rc), tbl: tbl.remove(r), }
    Some(b) => { never: never.remove(rc), tbl: tbl.insert(r, b), }
  }
}

///|
fn red_behaviour_discharge(
  o : (Bool, (@kernel.Constant, ReductionBehaviour?)),
) -> (Bool, (@kernel.Constant, ReductionBehaviour?))? raise {
  match o {
    (false, (gr, b)) => {
      let gref : @kernel.GlobRef = ConstRef(gr)
      let b = if @library.Global::is_in_section(gref) {
        let vars = @library.Global::section_instance(gref)
        let extra = vars.length()
        b.map(b => more_args(extra, b))
      } else {
        b
      }
      Some((false, (gr, b)))
    }
    (true, _) => None
  }
}

///|
let in_red_behaviour : ((Bool, (@kernel.Constant, ReductionBehaviour?))) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object("REDUCTIONBEHAVIOUR"),
    load_function: (i, o) => red_behaviour_load(i, o),
    cache_function: o => red_behaviour_load(1, o),
    classify_function: o => if o.0 { Dispose } else { Substitute },
    subst_function: (subst, orig) => {
      let (local_, (r, o)) = orig
      let r2 = @kernel.subst_constant(subst, r)
      if physical_equal(r2, r) {
        orig
      } else {
        (local_, (r2, o))
      }
    },
    discharge_function: red_behaviour_discharge,
  },
)

///|
/// [ReductionBehaviour.set ~local r b]
pub fn ReductionBehaviour::set(
  local_~ : Bool,
  r : @kernel.Constant,
  b : ReductionBehaviour?,
) -> Unit raise {
  @library.Lib::add_leaf(in_red_behaviour((local_, (r, b))))
}

///|
/// [ReductionBehaviour.get_from_db table r]
pub fn ReductionBehaviour::get_from_db(
  table : ReductionBehaviourDb,
  r : @kernel.Constant,
) -> ReductionBehaviour? {
  if table.never.mem(r.canonical) {
    Some(NeverUnfold)
  } else {
    table.tbl.get(r.canonize())
  }
}

///|
fn red_behaviour_print_from_db(
  table : ReductionBehaviourDb,
  r : @kernel.Constant,
) -> @lib.Pp raise {
  let pr_global = () => {
    @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), ConstRef(r))
  }
  match ReductionBehaviour::get_from_db(table, r) {
    None => @lib.mt()
    Some(b) => {
      let pp_nomatch = @lib.spc() +
        @lib.str("but avoid exposing match constructs")
      let pp_recargs = (recargs : @list.List[Int32]) => {
        @lib.spc() +
        @lib.str("when the ") +
        @lib.pr_enum(x => @lib.pr_nth(x + 1), recargs) +
        @lib.str(@clib.CString::plural(recargs.length(), " argument")) +
        @lib.str(
          @clib.CString::plural(
            if recargs.length() >= 2 {
              1
            } else {
              2
            },
            " evaluate",
          ),
        ) +
        @lib.str(" to a constructor")
      }
      let pp_nargs = (nargs : Int32) => {
        @lib.spc() +
        @lib.str("when applied to ") +
        @lib.int(nargs) +
        @lib.str(@clib.CString::plural(nargs, " argument"))
      }
      let pp_when = (w : WhenFlags) => {
        match w {
          { recargs: Empty, nargs: Some(0), } =>
            @lib.str("always unfold ") + pr_global()
          { recargs: Empty, nargs: Some(n), } =>
            @lib.str("unfold ") + pr_global() + pp_nargs(n)
          { recargs: Empty, nargs: None, } => @lib.str("unfold ") + pr_global()
          { recargs, nargs: Some(n), } if n >
            recargs.fold(init=0, (m, x) => if x > m { x } else { m }) =>
            @lib.str("unfold ") +
            pr_global() +
            pp_recargs(recargs) +
            @lib.str(" and") +
            pp_nargs(n)
          { recargs, .. } =>
            @lib.str("unfold ") + pr_global() + pp_recargs(recargs)
        }
      }
      let pp_behavior = match b {
        NeverUnfold => @lib.str("never unfold ") + pr_global()
        UnfoldWhen(x) => pp_when(x)
        UnfoldWhenNoMatch(x) => pp_when(x) + pp_nomatch
      }
      @lib.hov(2, @lib.str("The reduction tactics ") + pp_behavior)
    }
  }
}

///|
/// [ReductionBehaviour.Db.get ()]
pub fn ReductionBehaviourDb::get() -> ReductionBehaviourDb {
  red_behaviour_table.val
}

///|
/// [ReductionBehaviour.Db.empty]
pub fn ReductionBehaviourDb::empty() -> ReductionBehaviourDb {
  { never: @kernel.Pred::empty(), tbl: @sorted_map.SortedMap::empty(), }
}

///|
/// [ReductionBehaviour.Db.print]
pub fn ReductionBehaviourDb::print(
  table : ReductionBehaviourDb,
  r : @kernel.Constant,
) -> @lib.Pp raise {
  red_behaviour_print_from_db(table, r)
}

///|
/// [ReductionBehaviour.Db.all_never_unfold]
pub fn ReductionBehaviourDb::all_never_unfold(
  table : ReductionBehaviourDb,
) -> @kernel.Pred[@kernel.KerName] {
  table.never
}

///|
/// [ReductionBehaviour.get r]
pub fn ReductionBehaviour::get(r : @kernel.Constant) -> ReductionBehaviour? {
  ReductionBehaviour::get_from_db(ReductionBehaviourDb::get(), r)
}

///|
/// [ReductionBehaviour.print c]
pub fn ReductionBehaviour::print(c : @kernel.Constant) -> @lib.Pp raise {
  red_behaviour_print_from_db(ReductionBehaviourDb::get(), c)
}

// Stack ---------------------------------------------------------------------

///|
/// [Stack.case_stk]
pub(all) struct CaseStk {
  ci : @kernel.CaseInfo
  u : @kernel.Instance
  pms : Array[@kernel.Constr]
  ret : @kernel.CaseReturn
  iv : @kernel.CaseInvert
  brs : Array[@kernel.CaseBranch]
}

///|
/// [Stack.mkCaseStk]
pub fn mk_case_stk(
  ci : @kernel.CaseInfo,
  u : @kernel.Instance,
  pms : Array[@kernel.Constr],
  ret : @kernel.CaseReturn,
  iv : @kernel.CaseInvert,
  brs : Array[@kernel.CaseBranch],
) -> CaseStk {
  { ci, u, pms, ret, iv, brs, }
}

///|
/// [Stack.member]. [SApp(i, a, j)] is the app node of the arguments
/// [a[i..j]] (invariant: [i <= j]; the array is never reallocated).
pub(all) enum StackMember {
  SApp(Int32, Array[@kernel.Constr], Int32)
  SCase(CaseStk)
  SProj(@kernel.Projection, @kernel.Relevance)
  SFix(@kernel.Fixpoint, @list.List[StackMember])
  SPrimitive(
    @kernel.CPrimitive,
    (@kernel.Constant, @kernel.Instance),
    @list.List[StackMember],
    @list.List[@kernel.ArgKind],
  )
}

///|
/// [Stack.t]
pub type Stack = @list.List[StackMember]

///|
/// [Stack.pr_app_node]
pub fn stack_pr_app_node(
  pr : (@kernel.Constr) -> @lib.Pp,
  i : Int32,
  a : Array[@kernel.Constr],
  j : Int32,
) -> @lib.Pp {
  @lib.surround(@lib.prvect_with_sep(@lib.pr_comma, pr, a[i:j + 1]))
}

///|
fn stack_pr_member(
  pr_c : (@kernel.Constr) -> @lib.Pp,
  mem : StackMember,
) -> @lib.Pp {
  let pr_c = x => @lib.hov(1, pr_c(x))
  match mem {
    SApp(i, a, j) => @lib.str("ZApp") + stack_pr_app_node(pr_c, i, a, j)
    SCase(cs) =>
      @lib.str("ZCase(") +
      @lib.prvect_with_sep(
        @lib.pr_bar,
        (b : @kernel.CaseBranch) => pr_c(b.body),
        cs.brs,
      ) +
      @lib.str(")")
    SProj(p, _) =>
      @lib.str("ZProj(") +
      @lib.str(p.repr.ind.mind.to_string() + "#" + p.repr.arg.to_string()) +
      @lib.str(")")
    SFix(f, args) =>
      @lib.str("ZFix(") +
      pr_c(Fix(f)) +
      @lib.pr_comma() +
      stack_pr(pr_c, args) +
      @lib.str(")")
    SPrimitive(p, _, args, _) =>
      @lib.str("ZPrimitive(") +
      @lib.str(p.to_string()) +
      @lib.pr_comma() +
      stack_pr(pr_c, args) +
      @lib.str(")")
  }
}

///|
/// [Stack.pr]
pub fn stack_pr(pr_c : (@kernel.Constr) -> @lib.Pp, l : Stack) -> @lib.Pp {
  @lib.prlist_with_sep(
    @lib.pr_semicolon,
    x => @lib.hov(1, stack_pr_member(pr_c, x)),
    l,
  )
}

///|
/// [Stack.empty]
pub fn stack_empty() -> Stack {
  @list.List([])
}

///|
/// [Stack.is_empty]
pub fn stack_is_empty(s : Stack) -> Bool {
  s.is_empty()
}

///|
/// [Stack.append_app v s]
pub fn stack_append_app(v : Array[@kernel.Constr], s : Stack) -> Stack {
  let le = v.length()
  if le == 0 {
    s
  } else {
    s.prepend(SApp(0, v, le - 1))
  }
}

///|
/// [Stack.decomp_rev]: the last argument of the first app node.
pub fn stack_decomp_rev(s : Stack) -> (@kernel.Constr, Stack)? {
  match s {
    More(SApp(i, l, j), tail=sk) =>
      if i < j {
        Some((l[j], sk.prepend(SApp(i, l, j - 1))))
      } else {
        Some((l[j], sk))
      }
    _ => None
  }
}

///|
fn stack_decomp_node_last(
  i : Int32,
  l : Array[@kernel.Constr],
  j : Int32,
  sk : Stack,
) -> (@kernel.Constr, Stack) {
  if i < j {
    (l[j], sk.prepend(SApp(i, l, j - 1)))
  } else {
    (l[j], sk)
  }
}

///|
/// [Stack.compare_shape]
pub fn stack_compare_shape(stk1 : Stack, stk2 : Stack) -> Bool {
  fn compare_rec(bal : Int32, stk1 : Stack, stk2 : Stack) -> Bool {
    match (stk1, stk2) {
      (Empty, Empty) => bal == 0
      (More(SApp(i, _, j), tail=s1), _) =>
        compare_rec(bal + j + 1 - i, s1, stk2)
      (_, More(SApp(i, _, j), tail=s2)) =>
        compare_rec(bal - j - 1 + i, stk1, s2)
      (More(SCase(_), tail=s1), More(SCase(_), tail=s2)) =>
        bal == 0 && compare_rec(0, s1, s2)
      (More(SProj(_), tail=s1), More(SProj(_), tail=s2)) =>
        bal == 0 && compare_rec(0, s1, s2)
      (More(SFix(_, a1), tail=s1), More(SFix(_, a2), tail=s2)) =>
        bal == 0 && compare_rec(0, a1, a2) && compare_rec(0, s1, s2)
      (
        More(SPrimitive(_, _, a1, _), tail=s1),
        More(SPrimitive(_, _, a2, _), tail=s2),
      ) => bal == 0 && compare_rec(0, a1, a2) && compare_rec(0, s1, s2)
      _ => false
    }
  }

  compare_rec(0, stk1, stk2)
}

///|
/// [Stack.IncompatibleFold2]
pub(all) suberror IncompatibleFold2

///|
/// [Stack.fold2 f x sk1 sk2]: folds [f] on any pair of terms in
/// [(sk1, sk2)]; raises [IncompatibleFold2] when the stacks have
/// incompatible shapes.
pub fn[A] stack_fold2(
  f : (A, @kernel.Constr, @kernel.Constr) -> A raise,
  o : A,
  sk1 : Stack,
  sk2 : Stack,
) -> A raise {
  stack_fold2_rec(f, o, sk1.rev(), sk2.rev())
}

///|
fn[A] stack_fold2_rec(
  f : (A, @kernel.Constr, @kernel.Constr) -> A raise,
  o : A,
  sk1 : Stack,
  sk2 : Stack,
) -> A raise {
  match (sk1, sk2) {
    (Empty, Empty) => o
    (More(SApp(i1, a1, j1), tail=q1), More(SApp(i2, a2, j2), tail=q2)) => {
      let (t1, l1) = stack_decomp_node_last(i1, a1, j1, q1)
      let (t2, l2) = stack_decomp_node_last(i2, a2, j2, q2)
      stack_fold2_rec(f, f(o, t1, t2), l1, l2)
    }
    (More(SCase(c1), tail=q1), More(SCase(c2), tail=q2)) => {
      let mut o = o
      guard c1.pms.length() == c2.pms.length() else {
        raise @clib.InvalidArgument("Array.fold_left2")
      }
      for k in 0..<c1.pms.length() {
        o = f(o, c1.pms[k], c2.pms[k])
      }
      o = f(o, c1.ret.body, c2.ret.body)
      guard c1.brs.length() == c2.brs.length() else {
        raise @clib.InvalidArgument("Array.fold_left2")
      }
      for k in 0..<c1.brs.length() {
        o = f(o, c1.brs[k].body, c2.brs[k].body)
      }
      stack_fold2_rec(f, o, q1, q2)
    }
    (More(SProj(_), tail=q1), More(SProj(_), tail=q2)) =>
      stack_fold2_rec(f, o, q1, q2)
    (More(SFix(f1, s1), tail=q1), More(SFix(f2, s2), tail=q2)) => {
      let mut o = o
      let (a1, b1) = (f1.decl.types, f1.decl.bodies)
      let (a2, b2) = (f2.decl.types, f2.decl.bodies)
      guard b1.length() == b2.length() && a1.length() == a2.length() else {
        raise @clib.InvalidArgument("Array.fold_left2")
      }
      for k in 0..<b1.length() {
        o = f(o, b1[k], b2[k])
      }
      for k in 0..<a1.length() {
        o = f(o, a1[k], a2[k])
      }
      let o2 = stack_fold2_rec(f, o, s1.rev(), s2.rev())
      stack_fold2_rec(f, o2, q1, q2)
    }
    _ => raise IncompatibleFold2
  }
}

///|
/// [Stack.append_app_list l s]
pub fn stack_append_app_list(
  l : @list.List[@kernel.Constr],
  s : Stack,
) -> Stack {
  stack_append_app(l.to_array(), s)
}

///|
/// [Stack.args_size]
pub fn stack_args_size(s : Stack) -> Int32 {
  let mut n = 0
  let mut s = s
  while s is More(SApp(i, _, j), tail=rest) {
    n = n + j + 1 - i
    s = rest
  }
  n
}

///|
/// [Stack.strip_app s] = [(s1, s2)] with [s = s1 @ s2], [s1] purely
/// applicative and [s2] not starting with an argument.
pub fn stack_strip_app(s : Stack) -> (Stack, Stack) {
  let out = []
  let mut s = s
  while s is More(SApp(_) as e, tail=rest) {
    out.push(e)
    s = rest
  }
  (@list.List(out), s)
}

///|
/// [Stack.strip_n_app n s]: the first [n] arguments, the [n+1]-th one and
/// the remaining stack, if there are enough arguments.
pub fn stack_strip_n_app(
  n : Int32,
  s : Stack,
) -> (Stack, @kernel.Constr, Stack)? {
  let out = []
  let mut n = n
  let mut s = s
  while true {
    match s {
      More(SApp(i, a, j) as e, tail=rest) => {
        let nb = j - i + 1
        if n >= nb {
          n = n - nb
          out.push(e)
          s = rest
        } else {
          let p = i + n
          if n != 0 {
            out.push(SApp(i, a, p - 1))
          }
          let after = if j > p { rest.prepend(SApp(p + 1, a, j)) } else { rest }
          return Some((@list.List(out), a[p], after))
        }
      }
      _ => return None
    }
  }
  None
}

///|
/// [Stack.decomp]: the first argument of the stack.
pub fn stack_decomp(s : Stack) -> (@kernel.Constr, Stack)? {
  match stack_strip_n_app(0, s) {
    Some((_, a, s)) => Some((a, s))
    None => None
  }
}

///|
/// [Stack.not_purely_applicative]
pub fn stack_not_purely_applicative(args : Stack) -> Bool {
  args.any(m => {
    match m {
      SFix(_) | SCase(_) | SProj(_) => true
      SApp(_) | SPrimitive(_) => false
    }
  })
}

///|
/// [Stack.list_of_app_stack s]: [Some] of the arguments if [s] is purely
/// applicative.
pub fn stack_list_of_app_stack(s : Stack) -> @list.List[@kernel.Constr]? {
  let out = []
  let mut s = s
  while s is More(SApp(i, a, j), tail=rest) {
    for k in i..<=j {
      out.push(a[k])
    }
    s = rest
  }
  match s {
    Empty => Some(@list.List(out))
    _ => None
  }
}

///|
/// [Stack.tail n s]: drop [n] arguments; raises [Invalid_argument] when [s]
/// has fewer.
pub fn stack_tail(n0 : Int32, s0 : Stack) -> Stack raise {
  let mut n = n0
  let mut s = s0
  while n != 0 {
    match s {
      More(SApp(i, a, j), tail=rest) => {
        let nb = j - i + 1
        if n >= nb {
          n = n - nb
          s = rest
        } else {
          let p = i + n
          return if j >= p { rest.prepend(SApp(p, a, j)) } else { rest }
        }
      }
      _ => raise @clib.InvalidArgument("Reductionops.Stack.tail")
    }
  }
  s
}

///|
/// [Stack.nth s p] ([None] for OCaml's [Not_found]).
pub fn stack_nth(s : Stack, p : Int32) -> @kernel.Constr? {
  match stack_strip_n_app(p, s) {
    Some((_, el, _)) => Some(el)
    None => None
  }
}

///|
/// [Stack.zip sigma (f, s)]
pub fn stack_zip(
  sigma : @engine.EvarMap,
  fs : (@kernel.Constr, Stack),
) -> @kernel.Constr {
  let (f0, s0) = fs
  let mut f = f0
  let mut s = s0
  while true {
    match s {
      Empty => break
      More(SApp(i, a, j), tail=rest) => {
        let a2 = if i == 0 && j == a.length() - 1 {
          a
        } else {
          a[i:j + 1].to_owned()
        }
        f = @engine.mk_app_e(f, a2)
        s = rest
      }
      More(SCase(cs), tail=rest) => {
        f = Case(cs.ci, cs.u, cs.pms, cs.ret, cs.iv, f, cs.brs)
        s = rest
      }
      More(SFix(fix, st), tail=rest) => {
        let g = f
        f = @engine.mk_fix(fix)
        s = st.concat(stack_append_app([g], rest))
      }
      More(SProj(p, r), tail=rest) => {
        f = @engine.mk_proj(p, r, f)
        s = rest
      }
      More(SPrimitive(_, c, args, _), tail=rest) => {
        let g = f
        f = @engine.mk_const_u(c.0, c.1)
        s = args.concat(stack_append_app([g], rest))
      }
    }
  }
  ignore(sigma)
  f
}

///|
/// [Stack.check_native_args op stk]: enough arguments on [stk] w.r.t. the
/// arity of [op].
pub fn stack_check_native_args(op : @kernel.CPrimitive, stk : Stack) -> Bool {
  let nargs = op.arity()
  let rargs = stack_args_size(stk)
  nargs <= rargs
}

///|
/// [Stack.get_next_primitive_args kargs stk]
pub fn stack_get_next_primitive_args(
  kargs : @list.List[@kernel.ArgKind],
  stk : Stack,
) -> (@list.List[@kernel.ArgKind], (Stack, @kernel.Constr, Stack)?) {
  let mut n = 0
  let mut k = kargs
  while k is More(Kparam, tail=rest) {
    n = n + 1
    k = rest
  }
  (kargs.drop(n + 1), stack_strip_n_app(n, stk))
}

///|
/// [Stack.expand_case env sigma case_stk]
pub fn stack_expand_case(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cs : CaseStk,
) -> (
  @kernel.CaseInfo,
  @kernel.Instance,
  Array[@kernel.Constr],
  ((@kernel.RelContext, @kernel.Constr), @kernel.Relevance),
  Array[(@kernel.RelContext, @kernel.Constr)],
) {
  let dummy = @engine.mk_prop
  let (ci, u, pms, t, _, _, br) = @engine.annotate_case(
    env,
    sigma,
    Case(cs.ci, cs.u, cs.pms, cs.ret, cs.iv, dummy, cs.brs),
  )
  (ci, u, pms, t, br)
}

// States and reduction functions -------------------------------------------

///|
/// [state]
pub type State = (@kernel.Constr, Stack)

///|
/// [pr_state env sigma (tm, sk)]
pub fn pr_state(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : State,
) -> @lib.Pp {
  let pr = c => @engine.Internal::print_constr_env(env, sigma, c)
  @lib.h(pr(s.0) + @lib.str("|") + @lib.cut() + stack_pr(pr, s.1))
}

///|
/// [apply_subst env sigma t stack]: substitute the successive lambdas of
/// [t] by the arguments of [stack].
fn apply_subst(
  env0 : @list.List[@kernel.Constr],
  sigma : @engine.EvarMap,
  t0 : @kernel.Constr,
  stack0 : Stack,
) -> (@kernel.Constr, Stack) {
  let env = env0.to_array()
  env.rev_in_place()
  let mut t = t0
  let mut stack = stack0
  while true {
    match (stack_decomp(stack), @engine.kind(sigma, t)) {
      (Some((h, stacktl)), Lambda(_, _, c)) => {
        env.push(h)
        t = c
        stack = stacktl
      }
      _ => break
    }
  }
  env.rev_in_place()
  (@kernel.substl(env, t), stack)
}

///|
/// [beta_applist sigma (c, l)]
pub fn beta_applist(
  sigma : @engine.EvarMap,
  cl : (@kernel.Constr, @list.List[@kernel.Constr]),
) -> @kernel.Constr {
  stack_zip(
    sigma,
    apply_subst(
      @list.List([]),
      sigma,
      cl.0,
      stack_append_app_list(cl.1, stack_empty()),
    ),
  )
}

///|
/// [reducible_mind_case sigma c]
pub fn reducible_mind_case(sigma : @engine.EvarMap, c : @kernel.Constr) -> Bool {
  match @engine.kind(sigma, c) {
    Construct(_) | CoFix(_) => true
    _ => false
  }
}

///|
/// [contract_cofix sigma cofix]
pub fn contract_cofix(
  _sigma : @engine.EvarMap,
  cofix : @kernel.CoFixpoint,
) -> @kernel.Constr {
  let bodies = cofix.decl.bodies
  let nbodies = bodies.length()
  let closure = Array::makei(nbodies, j => {
    let ind = nbodies - j - 1
    @engine.mk_cofix({ index: ind, decl: cofix.decl, })
  })
  @kernel.substl(closure, bodies[cofix.index])
}

///|
fn reduce_and_refold_cofix(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  cofix : @kernel.CoFixpoint,
  sk : Stack,
) -> (@kernel.Constr, Stack) {
  let raw_answer = contract_cofix(sigma, cofix)
  apply_subst(@list.List([]), sigma, raw_answer, sk)
}

///|
/// [contract_fix sigma fix]: contracts [FIX[nl;i](A1...Ak;[F1...Fk]{B1...Bk})]
/// to [Bi[Fj --> FIX[nl;j](A1...Ak;[F1...Fk]{B1...Bk})]].
pub fn contract_fix(
  _sigma : @engine.EvarMap,
  fix : @kernel.Fixpoint,
) -> @kernel.Constr {
  let nbodies = fix.recindxs.length()
  let closure = Array::makei(nbodies, j => {
    let ind = nbodies - j - 1
    @engine.mk_fix({ recindxs: fix.recindxs, index: ind, decl: fix.decl, })
  })
  @kernel.substl(closure, fix.decl.bodies[fix.index])
}

///|
fn reduce_and_refold_fix(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  fix : @kernel.Fixpoint,
  sk : Stack,
) -> (@kernel.Constr, Stack) {
  let raw_answer = contract_fix(sigma, fix)
  apply_subst(@list.List([]), sigma, raw_answer, sk)
}

// Primitive reduction (CredNative) ------------------------------------------

///|
fn cnative_construct(c : @kernel.Constructor) -> @kernel.Constr {
  @engine.mk_construct_u(c, @engine.EInstance::empty())
}

///|
/// [CNativeEntries] for the evar map [sigma].
fn cnative_entries(
  sigma : @engine.EvarMap,
) -> @kernel.NativeEntries[@kernel.Constr] {
  {
    get_int: e => {
      match @engine.kind(sigma, e) {
        Int(i) => Some(i)
        _ => None
      }
    },
    get_float: e => {
      match @engine.kind(sigma, e) {
        Float(f) => Some(f)
        _ => None
      }
    },
    get_string: e => {
      match @engine.kind(sigma, e) {
        String(s) => Some(s)
        _ => None
      }
    },
    get_parray: e => {
      match @engine.kind(sigma, e) {
        Array(_, t, def, _) => Some((0, @kernel.Parray::of_array(t, def)))
        _ => None
      }
    },
    trivial_lift: _ => true,
    lift: (_, v) => v,
    mk_int: (_, i) => Int(i),
    mk_float: (_, f) => Float(f),
    mk_string: (_, s) => String(s),
    mk_bool: (env, b) => {
      let (ct, cf) = @kernel.get_bool_constructors(env)
      cnative_construct(if b { ct } else { cf })
    },
    mk_carry: (env, b, e) => {
      let int_ty = @kernel.mk_const(@kernel.get_int_type(env))
      let (c0, c1) = @kernel.get_carry_constructors(env)
      @engine.mk_app_e(cnative_construct(if b { c1 } else { c0 }), [int_ty, e])
    },
    mk_int_pair: (env, e1, e2) => {
      let int_ty = @kernel.mk_const(@kernel.get_int_type(env))
      let c = @kernel.get_pair_constructor(env)
      @engine.mk_app_e(cnative_construct(c), [int_ty, int_ty, e1, e2])
    },
    mk_float_int_pair: (env, f, i) => {
      let float_ty = @kernel.mk_const(@kernel.get_float_type(env))
      let int_ty = @kernel.mk_const(@kernel.get_int_type(env))
      let c = @kernel.get_pair_constructor(env)
      @engine.mk_app_e(cnative_construct(c), [float_ty, int_ty, f, i])
    },
    mk_lt: env => cnative_construct(@kernel.get_cmp_constructors(env).1),
    mk_eq: env => cnative_construct(@kernel.get_cmp_constructors(env).0),
    mk_gt: env => cnative_construct(@kernel.get_cmp_constructors(env).2),
    mk_flt: env => cnative_construct(@kernel.get_f_cmp_constructors(env).1),
    mk_feq: env => cnative_construct(@kernel.get_f_cmp_constructors(env).0),
    mk_fgt: env => cnative_construct(@kernel.get_f_cmp_constructors(env).2),
    mk_fnot_comparable: env => {
      cnative_construct(@kernel.get_f_cmp_constructors(env).3)
    },
    mk_pnormal: env => {
      cnative_construct(@kernel.get_f_class_constructors(env)[0])
    },
    mk_nnormal: env => {
      cnative_construct(@kernel.get_f_class_constructors(env)[1])
    },
    mk_psubn: env => cnative_construct(@kernel.get_f_class_constructors(env)[2]),
    mk_nsubn: env => cnative_construct(@kernel.get_f_class_constructors(env)[3]),
    mk_pzero: env => cnative_construct(@kernel.get_f_class_constructors(env)[4]),
    mk_nzero: env => cnative_construct(@kernel.get_f_class_constructors(env)[5]),
    mk_pinf: env => cnative_construct(@kernel.get_f_class_constructors(env)[6]),
    mk_ninf: env => cnative_construct(@kernel.get_f_class_constructors(env)[7]),
    mk_nan: env => cnative_construct(@kernel.get_f_class_constructors(env)[8]),
    mk_array: (_, u, t, ty) => {
      let (t, def) = t.to_array()
      Array(u, t, def, ty)
    },
  }
}

///|
/// [CredNative.red_prim env sigma p u args]
pub fn cred_native_red_prim(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @kernel.CPrimitive,
  u : @kernel.Instance,
  args : Array[@kernel.Constr],
) -> @kernel.Constr? {
  @kernel.red_prim(cnative_entries(sigma), env, p, u, args)
}

// Iota / rewrite rules ------------------------------------------------------

///|
fn apply_branch(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cstr : @kernel.Constructor,
  args : Stack,
  cs : CaseStk,
) -> @kernel.Constr raise {
  let i = cstr.idx
  let ci = cs.ci
  let args = stack_tail(ci.npar, args)
  let args = match stack_list_of_app_stack(args) {
    Some(a) => a
    None => abort("Option.get: Reductionops.apply_branch")
  }
  let br = cs.brs[i - 1]
  if ci.cstr_nargs[i - 1] == ci.cstr_ndecls[i - 1] {
    // No let-bindings
    let subst = args.to_array()
    subst.rev_in_place()
    @kernel.substl(subst, br.body)
  } else {
    // For backwards compat with unification, we do not reduce the
    // let-bindings upfront.
    let ctx = @engine.expand_branch_e(env, sigma, cs.u, cs.pms, cstr, br)
    @engine.applist(@engine.it_mk_lambda_or_letin_e(br.body, ctx), args)
  }
}

///|
/// [Partial_subst.t] on evar-insensitive terms.
priv struct EPSubst {
  terms : Array[@kernel.Constr?]
  quals : Array[@kernel.Quality?]
  univs : Array[@kernel.Level?]
}

///|
fn epsubst_make(n : (Int32, Int32, Int32)) -> EPSubst {
  {
    terms: Array::make(n.0, None),
    quals: Array::make(n.1, None),
    univs: Array::make(n.2, None),
  }
}

///|
fn[A] epsubst_write_once(a : Array[A?], i : Int32, v : A) -> Array[A?] {
  guard a[i] is None else { abort("Partial_subst: already set") }
  let a = a.copy()
  a[i] = Some(v)
  a
}

///|
fn EPSubst::add_term(self : EPSubst, i : Int32, t : @kernel.Constr) -> EPSubst {
  { ..self, terms: epsubst_write_once(self.terms, i - 1, t), }
}

///|
fn EPSubst::maybe_add_quality(
  self : EPSubst,
  io : Int32?,
  q : @kernel.Quality,
) -> EPSubst {
  match io {
    None => self
    Some(i) => { ..self, quals: epsubst_write_once(self.quals, i, q), }
  }
}

///|
fn EPSubst::maybe_add_univ(
  self : EPSubst,
  io : Int32?,
  u : @kernel.Level,
) -> EPSubst {
  match io {
    None => self
    Some(i) => { ..self, univs: epsubst_write_once(self.univs, i, u), }
  }
}

///|
fn[A] epsubst_unwrap_all(a : Array[A?]) -> Array[A] {
  a.map(x => {
    match x {
      Some(v) => v
      None => abort("Partial_subst.to_arrays: missing value")
    }
  })
}

///|
/// [Sorts.Quality.pattern_match]
fn equality_pattern_match(
  ps : @kernel.QualityPattern,
  q : @kernel.Quality,
  s : EPSubst,
) -> EPSubst? {
  match (ps, q) {
    (PQConstant(qc), QConstant(qc2)) => if qc == qc2 { Some(s) } else { None }
    (PQGlobal(qg), QGlobal(qg2)) => if qg == qg2 { Some(s) } else { None }
    (PQVar(qio), q) => Some(s.maybe_add_quality(qio, q))
    _ => None
  }
}

///|
fn extract_universe_level(u : @kernel.Universe) -> @kernel.Level {
  match u.level() {
    Some(l) => l
    None => abort("Tried to extract level of an algebraic universe")
  }
}

///|
fn extract_sort_level(s : @kernel.Sort) -> @kernel.Level {
  match s {
    Type(u) | GSort(_, u) | VSort(_, u) => extract_universe_level(u)
    Prop | SProp | Set => @kernel.Level::set()
  }
}

///|
/// [Sorts.pattern_match]
fn esort_pattern_match(
  ps : @kernel.SortPattern,
  s : @kernel.Sort,
  qs : EPSubst,
) -> EPSubst? {
  match (ps, s) {
    (PSProp, Prop) => Some(qs)
    (PSSProp, SProp) => Some(qs)
    (PSSet, Set) => Some(qs)
    (PSType(uio), Set) => Some(qs.maybe_add_univ(uio, @kernel.Level::set()))
    (PSType(uio), Type(u)) =>
      Some(qs.maybe_add_univ(uio, extract_universe_level(u)))
    (PSGlobal(qg, uio), GSort(qg2, u)) =>
      if qg == qg2 {
        Some(qs.maybe_add_univ(uio, extract_universe_level(u)))
      } else {
        None
      }
    (PSQSort(qio, uio), s) =>
      Some(
        qs
        .maybe_add_quality(qio, s.quality())
        .maybe_add_univ(uio, extract_sort_level(s)),
      )
    _ => None
  }
}

///|
/// [match_einstance sigma pu u psubst]
fn match_einstance(
  sigma : @engine.EvarMap,
  mask : @kernel.InstanceMask,
  u : @kernel.Instance,
  psubst : EPSubst,
) -> EPSubst raise {
  let u = @engine.EInstance::kind(sigma, u)
  guard mask.univs.length() == u.univs.length() &&
    mask.quals.length() == u.quals.length() else {
    raise @clib.InvalidArgument("Array.fold_left2")
  }
  let mut s = psubst
  for i, m in mask.univs {
    s = s.maybe_add_univ(m, u.univs[i])
  }
  for i, m in mask.quals {
    match equality_pattern_match(m, u.quals[i], s) {
      Some(s2) => s = s2
      None => raise PatternFailure
    }
  }
  s
}

///|
fn match_sort(
  ps : @kernel.SortPattern,
  s : @kernel.Sort,
  psubst : EPSubst,
) -> EPSubst raise PatternFailure {
  match esort_pattern_match(ps, s, psubst) {
    Some(p) => p
    None => raise PatternFailure
  }
}

///|
fn rel_context_append(
  a : @list.List[@kernel.RelDecl],
  ctx : @kernel.RelContext,
) -> @kernel.RelContext {
  { decls: a.concat(ctx.decls), }
}

///|
fn match_arg_pattern(
  whrec : (@kernel.RelContext, State) -> State raise,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @kernel.RelContext,
  psubst : EPSubst,
  p : @kernel.PatternArgument,
  t : @kernel.Constr,
) -> EPSubst raise {
  match p {
    EHole(i) => psubst.add_term(i, @engine.it_mk_lambda_or_letin_e(t, ctx))
    EHoleIgnored => psubst
    ERigid(he) => {
      let (t, stk) = whrec(ctx, (t, stack_empty()))
      let psubst = match_rigid_arg_pattern(
        whrec,
        env,
        sigma,
        ctx,
        psubst,
        he.head,
        t,
      )
      let (psubst, stk) = apply_rule(
        whrec,
        env,
        sigma,
        ctx,
        psubst,
        @list.List(he.elims),
        stk,
      )
      if stack_is_empty(stk) {
        psubst
      } else {
        raise PatternFailure
      }
    }
  }
}

///|
fn match_binders_pattern(
  whrec : (@kernel.RelContext, State) -> State raise,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @kernel.RelContext,
  psubst : EPSubst,
  ptys : Array[@kernel.PatternArgument],
  ntys : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
) -> (EPSubst, @kernel.RelContext) raise {
  let ctx2 = ntys.map(nt => @kernel.RelDecl::LocalAssum(nt.0, nt.1))
  let tys = ntys.rev_map(nt => nt.1).to_array()
  let na = tys.length()
  let mut psubst = psubst
  for i in 0..<na {
    let ctx_i = rel_context_append(ctx2.drop(na - i), ctx)
    psubst = match_arg_pattern(
      whrec,
      env,
      sigma,
      ctx_i,
      psubst,
      ptys[i],
      tys[i],
    )
  }
  (psubst, rel_context_append(ctx2, ctx))
}

///|
fn match_rigid_arg_pattern(
  whrec : (@kernel.RelContext, State) -> State raise,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @kernel.RelContext,
  psubst : EPSubst,
  p : @kernel.HeadPattern,
  t : @kernel.Constr,
) -> EPSubst raise {
  match (p, @engine.kind(sigma, t)) {
    (PHInd(ind, pu), Ind(ind2, u)) =>
      if ind == ind2 {
        match_einstance(sigma, pu, u, psubst)
      } else {
        raise PatternFailure
      }
    (PHConstr(c, pu), Construct(c2, u)) =>
      if c == c2 {
        match_einstance(sigma, pu, u, psubst)
      } else {
        raise PatternFailure
      }
    (PHRel(i), Rel(n)) if i == n => psubst
    (PHSort(ps), Sort(s)) =>
      match_sort(ps, @engine.ESorts::kind(sigma, s), psubst)
    (PHSymbol(c, pu), Const(c2, u)) =>
      if c == c2 {
        match_einstance(sigma, pu, u, psubst)
      } else {
        raise PatternFailure
      }
    (PHInt(i), Int(i2)) => if i == i2 { psubst } else { raise PatternFailure }
    (PHFloat(f), Float(f2)) =>
      if @kernel.float64_equal(f, f2) {
        psubst
      } else {
        raise PatternFailure
      }
    (PHString(s), String(s2)) =>
      if s == s2 {
        psubst
      } else {
        raise PatternFailure
      }
    (PHLambda(ptys, pbod), _) => {
      let (ntys, _) = @engine.decompose_lambda_e(sigma, t)
      let na = ntys.length()
      let np = ptys.length()
      if np > na {
        raise PatternFailure
      }
      let (ntys, body) = @engine.decompose_lambda_n(sigma, np, t)
      let (psubst, ctx2) = match_binders_pattern(
        whrec, env, sigma, ctx, psubst, ptys, ntys,
      )
      match_arg_pattern(whrec, env, sigma, ctx2, psubst, ERigid(pbod), body)
    }
    (PHProd(ptys, pbod), _) => {
      let (ntys, _) = @engine.decompose_prod_e(sigma, t)
      let na = ntys.length()
      let np = ptys.length()
      if np > na {
        raise PatternFailure
      }
      let (ntys, body) = @engine.decompose_prod_n(sigma, np, t)
      let (psubst, ctx2) = match_binders_pattern(
        whrec, env, sigma, ctx, psubst, ptys, ntys,
      )
      match_arg_pattern(whrec, env, sigma, ctx2, psubst, pbod, body)
    }
    _ => raise PatternFailure
  }
}

///|
fn extract_n_stack(
  n : Int32,
  s : Stack,
) -> (Array[@kernel.Constr], Stack) raise {
  let args = []
  let mut s = s
  for _ in 0..<n {
    match stack_decomp(s) {
      Some((arg, rest)) => {
        args.push(arg)
        s = rest
      }
      None => raise PatternFailure
    }
  }
  (args, s)
}

///|
fn apply_rule(
  whrec : (@kernel.RelContext, State) -> State raise,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @kernel.RelContext,
  psubst : EPSubst,
  es : @list.List[@kernel.PatternElimination],
  stk : Stack,
) -> (EPSubst, Stack) raise {
  match (es, stk) {
    (Empty, _) => (psubst, stk)
    (More(PEApp(pargs), tail=e), s) => {
      let np = pargs.length()
      let (args, s) = extract_n_stack(np, s)
      let mut psubst = psubst
      for i in 0..<np {
        psubst = match_arg_pattern(
          whrec,
          env,
          sigma,
          ctx,
          psubst,
          pargs[i],
          args[i],
        )
      }
      apply_rule(whrec, env, sigma, ctx, psubst, e, s)
    }
    (More(PECase(pind, pret, pbrs), tail=e), More(SCase(cs), tail=s)) => {
      if pind != cs.ci.ind {
        raise PatternFailure
      }
      let dummy = @engine.mk_prop
      let (_, _, _, ((ntys_ret, ret), _), _, _, brs) = @engine.annotate_case(
        env,
        sigma,
        Case(cs.ci, cs.u, cs.pms, cs.ret, NoInvert, dummy, cs.brs),
      )
      let mut psubst = match_arg_pattern(
        whrec,
        env,
        sigma,
        rel_context_append(ntys_ret.decls, ctx),
        psubst,
        pret,
        ret,
      )
      guard pbrs.length() == brs.length() else {
        raise @clib.InvalidArgument("Array.fold_left2")
      }
      for i, pat in pbrs {
        let (ctx2, br) = brs[i]
        psubst = match_arg_pattern(
          whrec,
          env,
          sigma,
          rel_context_append(ctx2.decls, ctx),
          psubst,
          pat,
          br,
        )
      }
      apply_rule(whrec, env, sigma, ctx, psubst, e, s)
    }
    (More(PEProj(proj), tail=e), More(SProj(proj2, _), tail=s)) => {
      if proj != proj2.repr {
        raise PatternFailure
      }
      apply_rule(whrec, env, sigma, ctx, psubst, e, s)
    }
    _ => raise PatternFailure
  }
}

///|
/// [apply_rules whrec env sigma u rules stk]
pub fn apply_rules(
  whrec : (@kernel.RelContext, State) -> State raise,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  u : @kernel.Instance,
  r : Array[@kernel.MachineRewriteRule],
  stk : Stack,
) -> (@kernel.Constr, Stack) raise {
  for rule in r {
    let (pu, elims) = rule.lhs_pat
    let result = try {
      let psubst = epsubst_make(rule.nvars)
      let psubst = match_einstance(sigma, pu, u, psubst)
      let (psubst, stk) = apply_rule(
        whrec,
        env,
        sigma,
        @kernel.empty_rel_context,
        psubst,
        @list.List(elims),
        stk,
      )
      let subst = epsubst_unwrap_all(psubst.terms)
      let qsubst = epsubst_unwrap_all(psubst.quals)
      let usubst = epsubst_unwrap_all(psubst.univs)
      let usubst : @kernel.Instance = { quals: qsubst, univs: usubst, }
      let rhsu = @engine.Vars::subst_instance_constr(usubst, rule.rhs)
      let rhs2 = @kernel.substl(subst, rhsu)
      Some((rhs2, stk))
    } catch {
      PatternFailure => None
      e => raise e
    }
    if result is Some(r) {
      return r
    }
  }
  raise PatternFailure
}

///|
fn debug_rakam_state(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  stack : Stack,
) -> Unit raise {
  if debug_RAKAM_is_set() {
    let pr = c => @engine.Internal::print_constr_env(env, sigma, c)
    debug_RAKAM(() => {
      @lib.h(
        @lib.str("<<") +
        pr(x) +
        @lib.str("|") +
        @lib.cut() +
        stack_pr(pr, stack) +
        @lib.str(">>"),
      )
    })
  }
}

///|
/// [whd_state_gen flags ?metas env sigma s]: the reduction machine with
/// global environment.
pub fn whd_state_gen(
  flags : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : State,
  metas? : MetaHandler,
) -> State raise {
  let mut x = s.0
  let mut stack = s.1
  let fold = (c0 : @kernel.Constr, stack : Stack) => {
    debug_RAKAM(() => @lib.str("<><><><><>"))
    (c0, stack)
  }
  while true {
    @lib.Control::check_for_interrupt()
    debug_rakam_state(env, sigma, x, stack)
    let c0 = @engine.kind(sigma, x)
    match c0 {
      Rel(n) if flags.set(@kernel.fDELTA) =>
        match @engine.lookup_rel(n, env) {
          Some(LocalDef(_, body, _)) => x = @kernel.lift(n, body)
          Some(_) => return fold(c0, stack)
          None => raise @library.NotFound
        }
      Var(id) if flags.set(VAR(id)) =>
        match @engine.lookup_named(id, env) {
          Some(NLocalDef(_, _, body, _)) => x = body
          Some(_) => return fold(c0, stack)
          None => raise @library.NotFound
        }
      Evar(_) => return fold(c0, stack)
      Meta(ev) =>
        match safe_meta_value(metas, ev) {
          Some(body) => x = body
          None => return fold(c0, stack)
        }
      Const(c, u) => {
        let x0 = x
        let stack0 = stack
        reduction_effect_hook(env, sigma, c, () => {
          stack_zip(sigma, (x0, stack_strip_app(stack0).0))
        })
        if flags.set(CONST(c)) {
          let r : Result[@kernel.Constr, @kernel.ConstEvaluationResult] = try
            @engine.constant_value_in(env, sigma, (c, u))
          catch {
            @kernel.NotEvaluableConst(r) => Err(r)
            e => raise e
          } noraise {
            body => Ok(body)
          }
          match r {
            Ok(body) => x = body
            Err(IsPrimitive(_, p)) if stack_check_native_args(p, stack) => {
              let kargs = @list.List(p.kind())
              let (kargs, o) = stack_get_next_primitive_args(kargs, stack)
              // Should not fail thanks to [check_native_args]
              guard o is Some((before, a, after)) else {
                abort("Option.get: Reductionops.whd_state_gen")
              }
              x = a
              stack = after.prepend(SPrimitive(p, (c, u), before, kargs))
            }
            Err(HasRules(_, b, r)) => {
              let red_fun = (ctx : @kernel.RelContext, st : State) => {
                let env = @engine.push_rel_context(ctx, env)
                whd_state_gen(flags, env, sigma, st, metas?)
              }
              let res = try
                apply_rules(red_fun, env, sigma, u, r, stack)
              catch {
                PatternFailure => None
                e => raise e
              } noraise {
                r => Some(r)
              }
              match res {
                Some((rhs, stk)) => {
                  x = rhs
                  stack = stk
                }
                None => {
                  if !b {
                    return fold(c0, stack)
                  }
                  match stack_strip_app(stack) {
                    (args, More(SFix(f, s1), tail=s2)) if flags.set(
                        @kernel.fFIX,
                      ) => {
                      let x2 = stack_zip(sigma, (x, args))
                      let out_sk = s1.concat(stack_append_app([x2], s2))
                      let (nx, ns) = reduce_and_refold_fix(
                        env, sigma, f, out_sk,
                      )
                      x = nx
                      stack = ns
                    }
                    _ => return fold(c0, stack)
                  }
                }
              }
            }
            Err(_) => return fold(c0, stack)
          }
        } else {
          return fold(c0, stack)
        }
      }
      Proj(p, r, c) if flags.red_projection(p) => {
        stack = stack.prepend(SProj(p, r))
        x = c
      }
      LetIn(_, b, _, c) if flags.set(@kernel.fZETA) => {
        let (nx, ns) = apply_subst(@list.List::singleton(b), sigma, c, stack)
        x = nx
        stack = ns
      }
      Cast(c, _, _) => x = c
      App(f, cl) => {
        stack = stack_append_app(cl, stack)
        x = f
      }
      Lambda(_) =>
        match stack_decomp(stack) {
          Some(_) if flags.set(@kernel.fBETA) => {
            let (nx, ns) = apply_subst(@list.List([]), sigma, x, stack)
            x = nx
            stack = ns
          }
          _ => return fold(c0, stack)
        }
      Case(ci, u, pms, p, iv, d, lf) => {
        stack = stack.prepend(SCase(mk_case_stk(ci, u, pms, p, iv, lf)))
        x = d
      }
      Fix(f) =>
        match stack_strip_n_app(f.recindxs[f.index], stack) {
          None => return fold(c0, stack)
          Some((bef, arg, s2)) => {
            stack = s2.prepend(SFix(f, bef))
            x = arg
          }
        }
      Construct(cstr, _) => {
        let use_match = flags.set(@kernel.fMATCH)
        let use_fix = flags.set(@kernel.fFIX)
        if use_match || use_fix {
          match stack_strip_app(stack) {
            (args, More(SCase(case), tail=s2)) if use_match => {
              x = apply_branch(env, sigma, cstr, args, case)
              stack = s2
            }
            (args, More(SProj(p, _), tail=s2)) if use_match => {
              x = match stack_nth(args, p.npars() + p.arg()) {
                Some(a) => a
                None => raise @library.NotFound
              }
              stack = s2
            }
            (args, More(SFix(f, s1), tail=s2)) if use_fix => {
              let x2 = stack_zip(sigma, (x, args))
              let out_sk = s1.concat(stack_append_app([x2], s2))
              let (nx, ns) = reduce_and_refold_fix(env, sigma, f, out_sk)
              x = nx
              stack = ns
            }
            (_, More(SApp(_), tail=_)) =>
              abort("assert false: Reductionops.whd_state_gen")
            _ => return fold(c0, stack)
          }
        } else {
          return fold(c0, stack)
        }
      }
      CoFix(cofix) =>
        if flags.set(@kernel.fCOFIX) {
          match stack_strip_app(stack) {
            (_, More(SCase(_) | SProj(_), tail=_)) => {
              let (nx, ns) = reduce_and_refold_cofix(env, sigma, cofix, stack)
              x = nx
              stack = ns
            }
            _ => return fold(c0, stack)
          }
        } else {
          return fold(c0, stack)
        }
      Int(_) | Float(_) | String(_) | Array(_) =>
        match stack_strip_app(stack) {
          (_, More(SPrimitive(p, kn, rargs, kargs), tail=s)) => {
            let more_to_reduce = kargs.any(k => k is Kwhnf)
            if more_to_reduce {
              let (kargs, o) = stack_get_next_primitive_args(kargs, s)
              // Should not fail because Primitive is put on the stack only
              // if fully applied
              guard o is Some((before, a, after)) else {
                abort("Option.get: Reductionops.whd_state_gen")
              }
              let rargs2 = rargs.concat(stack_append_app([x], before))
              x = a
              stack = after.prepend(SPrimitive(p, kn, rargs2, kargs))
            } else {
              let n = kargs.length()
              let (args, s) = stack_strip_app(s)
              // [List.chop n args] on the members of the applicative stack
              let (args, extra_args) = if n <= args.length() {
                (args.take(n), args.drop(n))
              } else {
                (args, @list.List([]))
              }
              let args = match
                stack_list_of_app_stack(
                  rargs.concat(stack_append_app([x], args)),
                ) {
                Some(a) => a.to_array()
                None => abort("Option.get: Reductionops.whd_state_gen")
              }
              let s = extra_args.concat(s)
              match cred_native_red_prim(env, sigma, p, kn.1, args) {
                Some(t) => {
                  x = t
                  stack = s
                }
                None =>
                  return (
                    @engine.mk_app_e(@engine.mk_const_u(kn.0, kn.1), args),
                    s,
                  )
              }
            }
          }
          _ => return fold(c0, stack)
        }
      Rel(_) | Var(_) | LetIn(_) | Proj(_) => return fold(c0, stack)
      Sort(_) | Ind(_) | Prod(_) => return fold(c0, stack)
    }
  }
  (x, stack)
}

///|
/// [local_whd_state_gen flags ?metas env sigma s]: reduction machine
/// without global environment and refold machinery.
pub fn local_whd_state_gen(
  flags : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : State,
  metas? : MetaHandler,
) -> State raise {
  let mut x = s.0
  let mut stack = s.1
  while true {
    @lib.Control::check_for_interrupt()
    let c0 = @engine.kind(sigma, x)
    match c0 {
      LetIn(_, b, _, c) if flags.set(@kernel.fZETA) => {
        let (nx, ns) = apply_subst(@list.List::singleton(b), sigma, c, stack)
        x = nx
        stack = ns
      }
      Cast(c, _, _) => x = c
      App(f, cl) => {
        stack = stack_append_app(cl, stack)
        x = f
      }
      Lambda(_, _, c) =>
        match stack_decomp(stack) {
          Some((a, m)) if flags.set(@kernel.fBETA) => {
            let (nx, ns) = apply_subst(@list.List::singleton(a), sigma, c, m)
            x = nx
            stack = ns
          }
          _ => return (c0, stack)
        }
      Proj(p, r, c) if flags.red_projection(p) => {
        stack = stack.prepend(SProj(p, r))
        x = c
      }
      Case(ci, u, pms, p, iv, d, lf) => {
        stack = stack.prepend(SCase(mk_case_stk(ci, u, pms, p, iv, lf)))
        x = d
      }
      Fix(f) =>
        match stack_strip_n_app(f.recindxs[f.index], stack) {
          None => return (c0, stack)
          Some((bef, arg, s2)) => {
            stack = s2.prepend(SFix(f, bef))
            x = arg
          }
        }
      Evar(_) => return (c0, stack)
      Meta(ev) =>
        match safe_meta_value(metas, ev) {
          Some(c) => x = c
          None => return (c0, stack)
        }
      Construct(cstr, _) => {
        let use_match = flags.set(@kernel.fMATCH)
        let use_fix = flags.set(@kernel.fFIX)
        if use_match || use_fix {
          match stack_strip_app(stack) {
            (args, More(SCase(case), tail=s2)) if use_match => {
              x = apply_branch(env, sigma, cstr, args, case)
              stack = s2
            }
            (args, More(SProj(p, _), tail=s2)) if use_match => {
              x = match stack_nth(args, p.npars() + p.arg()) {
                Some(a) => a
                None => raise @library.NotFound
              }
              stack = s2
            }
            (args, More(SFix(f, s1), tail=s2)) if use_fix => {
              let x2 = stack_zip(sigma, (x, args))
              x = contract_fix(sigma, f)
              stack = s1.concat(stack_append_app([x2], s2))
            }
            (_, More(SApp(_), tail=_)) =>
              abort("assert false: Reductionops.local_whd_state_gen")
            _ => return (c0, stack)
          }
        } else {
          return (c0, stack)
        }
      }
      CoFix(cofix) =>
        if flags.set(@kernel.fCOFIX) {
          match stack_strip_app(stack) {
            (_, More(SCase(_) | SProj(_), tail=_)) =>
              x = contract_cofix(sigma, cofix)
            _ => return (c0, stack)
          }
        } else {
          return (c0, stack)
        }
      Rel(_)
      | Var(_)
      | Sort(_)
      | Prod(_)
      | LetIn(_)
      | Const(_)
      | Ind(_)
      | Proj(_)
      | Int(_)
      | Float(_)
      | String(_)
      | Array(_) => return (c0, stack)
    }
  }
  (x, stack)
}

///|
/// [state_reduction_function] with optional metas.
pub type StateReductionFunction = (
  @kernel.Env,
  @engine.EvarMap,
  State,
  MetaHandler?,
) -> State raise

///|
fn stack_red_of_state_red(
  f : StateReductionFunction,
  metas : MetaHandler?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  @engine.decompose_app_list(
    sigma,
    stack_zip(sigma, f(env, sigma, (x, stack_empty()), metas)),
  )
}

///|
fn red_is_whnf(delta : Bool, c : @kernel.Constr) -> Bool {
  match c {
    Const(_) | Var(_) => !delta
    Construct(_) | Ind(_) | Int(_) | Float(_) | String(_) | Sort(_) | Prod(_) =>
      true
    App(h, _) => red_is_whnf(delta, h)
    _ => false
  }
}

///|
/// [red_of_state_red ?metas ~delta f env sigma x]: preserves physical
/// equality if possible.
fn red_of_state_red(
  metas : MetaHandler?,
  delta : Bool,
  f : StateReductionFunction,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
) -> @kernel.Constr raise {
  if red_is_whnf(delta, x) {
    x
  } else {
    stack_zip(sigma, f(env, sigma, (x, stack_empty()), metas))
  }
}

///|
fn local_state(flags : @kernel.Reds) -> StateReductionFunction {
  (env, sigma, s, metas) => local_whd_state_gen(flags, env, sigma, s, metas?)
}

///|
fn global_state(flags : @kernel.Reds) -> StateReductionFunction {
  (env, sigma, s, metas) => whd_state_gen(flags, env, sigma, s, metas?)
}

// 0. No Reduction Functions

///|
/// [whd_nored_state]
pub fn whd_nored_state(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : State,
  metas? : MetaHandler,
) -> State raise {
  local_whd_state_gen(@kernel.no_red, env, sigma, s, metas?)
}

///|
/// [whd_nored_stack]
pub fn whd_nored_stack(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  stack_red_of_state_red(local_state(@kernel.no_red), metas, env, sigma, x)
}

///|
/// [whd_nored]
pub fn whd_nored(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> @kernel.Constr raise {
  red_of_state_red(metas, false, local_state(@kernel.no_red), env, sigma, x)
}

// 1. Beta Reduction Functions

///|
/// [whd_beta_state]
pub fn whd_beta_state(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : State,
  metas? : MetaHandler,
) -> State raise {
  local_whd_state_gen(@kernel.red_beta, env, sigma, s, metas?)
}

///|
/// [whd_beta_stack]
pub fn whd_beta_stack(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  stack_red_of_state_red(local_state(@kernel.red_beta), metas, env, sigma, x)
}

///|
/// [whd_beta]
pub fn whd_beta(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
) -> @kernel.Constr raise {
  red_of_state_red(None, false, local_state(@kernel.red_beta), env, sigma, x)
}

///|
/// [whd_betalet_stack]
pub fn whd_betalet_stack(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  stack_red_of_state_red(
    local_state(@kernel.red_betazeta),
    metas,
    env,
    sigma,
    x,
  )
}

///|
/// [whd_betalet]
pub fn whd_betalet(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
) -> @kernel.Constr raise {
  red_of_state_red(
    None,
    false,
    local_state(@kernel.red_betazeta),
    env,
    sigma,
    x,
  )
}

// 2. Delta Reduction Functions

///|
/// [whd_const c]
pub fn whd_const(
  c : @kernel.Constant,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
) -> @kernel.Constr raise {
  red_of_state_red(
    None,
    true,
    global_state(@kernel.mkflags([CONST(c)])),
    env,
    sigma,
    x,
  )
}

///|
/// [whd_delta_stack]
pub fn whd_delta_stack(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  stack_red_of_state_red(global_state(@kernel.red_delta), metas, env, sigma, x)
}

///|
/// [whd_delta]
pub fn whd_delta(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
) -> @kernel.Constr raise {
  red_of_state_red(None, true, global_state(@kernel.red_delta), env, sigma, x)
}

///|
/// [whd_betadeltazeta_stack]
pub fn whd_betadeltazeta_stack(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  stack_red_of_state_red(
    global_state(@kernel.red_betadeltazeta),
    metas,
    env,
    sigma,
    x,
  )
}

///|
/// [whd_betadeltazeta]
pub fn whd_betadeltazeta(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
) -> @kernel.Constr raise {
  red_of_state_red(
    None,
    true,
    global_state(@kernel.red_betadeltazeta),
    env,
    sigma,
    x,
  )
}

// 3. Iota reduction Functions

///|
/// [whd_betaiota_state]
pub fn whd_betaiota_state(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : State,
  metas? : MetaHandler,
) -> State raise {
  local_whd_state_gen(@kernel.red_betaiota, env, sigma, s, metas?)
}

///|
/// [whd_betaiota_stack]
pub fn whd_betaiota_stack(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  stack_red_of_state_red(
    local_state(@kernel.red_betaiota),
    metas,
    env,
    sigma,
    x,
  )
}

///|
/// [whd_betaiota]
pub fn whd_betaiota(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> @kernel.Constr raise {
  red_of_state_red(
    metas,
    false,
    local_state(@kernel.red_betaiota),
    env,
    sigma,
    x,
  )
}

///|
/// [whd_betaiotazeta_state]
pub fn whd_betaiotazeta_state(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : State,
  metas? : MetaHandler,
) -> State raise {
  local_whd_state_gen(@kernel.red_betaiotazeta, env, sigma, s, metas?)
}

///|
/// [whd_betaiotazeta_stack]
pub fn whd_betaiotazeta_stack(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  stack_red_of_state_red(
    local_state(@kernel.red_betaiotazeta),
    metas,
    env,
    sigma,
    x,
  )
}

///|
/// [whd_betaiotazeta]
pub fn whd_betaiotazeta(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> @kernel.Constr raise {
  red_of_state_red(
    metas,
    false,
    local_state(@kernel.red_betaiotazeta),
    env,
    sigma,
    x,
  )
}

///|
/// [whd_all_state]
pub fn whd_all_state(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : State,
  metas? : MetaHandler,
) -> State raise {
  whd_state_gen(@kernel.red_all, env, sigma, s, metas?)
}

///|
/// [whd_all_stack]
pub fn whd_all_stack(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  stack_red_of_state_red(global_state(@kernel.red_all), metas, env, sigma, x)
}

///|
/// [whd_all]
pub fn whd_all(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> @kernel.Constr raise {
  red_of_state_red(metas, true, global_state(@kernel.red_all), env, sigma, x)
}

///|
/// [whd_allnolet_state]
pub fn whd_allnolet_state(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : State,
  metas? : MetaHandler,
) -> State raise {
  whd_state_gen(@kernel.red_allnolet, env, sigma, s, metas?)
}

///|
/// [whd_allnolet_stack]
pub fn whd_allnolet_stack(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  stack_red_of_state_red(
    global_state(@kernel.red_allnolet),
    metas,
    env,
    sigma,
    x,
  )
}

///|
/// [whd_allnolet]
pub fn whd_allnolet(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
) -> @kernel.Constr raise {
  red_of_state_red(
    None,
    true,
    global_state(@kernel.red_allnolet),
    env,
    sigma,
    x,
  )
}

///|
/// [whd_stack_gen reds]
pub fn whd_stack_gen(
  reds : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  stack_red_of_state_red(global_state(reds), metas, env, sigma, x)
}

///|
/// [is_head_evar env sigma c]
pub fn is_head_evar(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool raise {
  let (head, _) = whd_all_state(env, sigma, (c, stack_empty()))
  @engine.is_evar(sigma, head)
}

// 4. Ad-hoc eta reduction

///|
/// [shrink_eta sigma c]
pub fn shrink_eta(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr {
  fn whrec(x : @kernel.Constr) -> @kernel.Constr {
    match @engine.kind(sigma, x) {
      Cast(c, _, _) => whrec(c)
      Lambda(_, _, c) => {
        let (f, cl) = @engine.decompose_app_e(sigma, whrec(c))
        let napp = cl.length()
        if napp > 0 {
          let x2 = whrec(cl[napp - 1])
          match @engine.kind(sigma, x2) {
            Rel(1) => {
              let lc = cl[0:napp - 1].to_owned()
              let u = @engine.mk_app_e(f, lc)
              if @engine.Vars::noccurn(sigma, 1, u) {
                @engine.pop(u)
              } else {
                x
              }
            }
            _ => x
          }
        } else {
          x
        }
      }
      _ => x
    }
  }

  whrec(c)
}

// 5. Zeta Reduction Functions

///|
/// [whd_zeta_stack]
pub fn whd_zeta_stack(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  metas? : MetaHandler,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  stack_red_of_state_red(local_state(@kernel.red_zeta), metas, env, sigma, x)
}

///|
/// [whd_zeta]
pub fn whd_zeta(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
) -> @kernel.Constr raise {
  red_of_state_red(None, false, local_state(@kernel.red_zeta), env, sigma, x)
}

// Reduction functions -------------------------------------------------------

///|
/// [whd_evar]
pub fn whd_evar(sigma : @engine.EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  @engine.whd_evar(sigma, c)
}

///|
/// [nf_evar]
pub fn nf_evar(sigma : @engine.EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  @engine.nf_evar(sigma, c)
}

///|
/// The anomalies of the reduction of an ill-typed term are user errors.
fn[T] ill_typed_term(e : Error) -> T raise {
  if @lib.CErrors::is_sync_anomaly(e) {
    @lib.user_err(
      loc?=@lib.Loc::get_loc(e),
      @lib.str("Tried to normalize ill-typed term"),
    )
  } else {
    raise e
  }
}

///|
/// [clos_norm_flags flgs env sigma t]
pub fn clos_norm_flags(
  flgs : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  @kernel.norm_term(
    @engine.create_clos_infos(env, sigma, flgs),
    @kernel.create_tab(),
    { subs: @kernel.subs_id(0), univs: @kernel.empty_instance, },
    t,
  ) catch {
    e => ill_typed_term(e)
  }
}

///|
/// [clos_whd_flags flgs env sigma t]
pub fn clos_whd_flags(
  flgs : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  @kernel.whd_val(
    @engine.create_clos_infos(env, sigma, flgs),
    @kernel.create_tab(),
    @kernel.inject(t),
  ) catch {
    e => ill_typed_term(e)
  }
}

///|
/// [nf_beta]
pub fn nf_beta(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  clos_norm_flags(@kernel.red_beta, env, sigma, t)
}

///|
/// [nf_betaiota]
pub fn nf_betaiota(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  clos_norm_flags(@kernel.red_betaiota, env, sigma, t)
}

///|
/// [nf_betaiotazeta]
pub fn nf_betaiotazeta(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  clos_norm_flags(@kernel.red_betaiotazeta, env, sigma, t)
}

///|
/// [nf_zeta]
pub fn nf_zeta(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  clos_norm_flags(@kernel.red_zeta, env, sigma, t)
}

///|
/// [nf_all]
pub fn nf_all(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  clos_norm_flags(@kernel.red_all, env, sigma, t)
}
