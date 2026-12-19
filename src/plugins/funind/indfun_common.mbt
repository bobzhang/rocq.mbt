// Port of plugins/funind/indfun_common.ml (+ indfun_common.mli): the
// common definitions of the functional induction plugin (generated names,
// the table of the functions defined by [Function], debugging, references
// to Corelib constants).
//
// Deviations:
// - Exceptions. [Building_graph], [Defining_principle] and [ToShow] are the
//   suberrors [BuildingGraph(e)], [DefiningPrinciple(e)] and [ToShow(e)].
//   [Not_found] raised by [locate_ind] / [locate_constant] is
//   [@clib.NotFound] (the [Nametab.locate] error); [locate_with_msg]
//   catches it (looking through a location wrapper).
// - The table. [from_function] / [from_graph] are summary references to
//   sorted maps. Upstream's [Cmap] is an HMap keyed by [Constant.CanOrd]
//   while [@kernel.KerPair]'s [Compare] is the HMap order of [UserOrd]:
//   [pr_table] (a debugging printer) lists the functions in that order,
//   which differs from upstream only for constants whose user and
//   canonical names differ. The payload of the library object
//   "FUNCTIONS_DB" ([FunctionInfo]) has a generated codec
//   (vo_codec_gen.mbt). The [==] tests of [subst_Function] are
//   [physical_equal] on the substituted names (a change of the user part
//   only is a change).
// - Debugging. The [Stack.t] of [do_observe_tac] is an array used as a
//   stack; [Stack.pop]'s [Stack.Empty] (when [tac] succeeds more than once)
//   is the private suberror [IfcStackEmpty], printed as OCaml prints it.
//   The option "Functional Induction Rewrite Dependent", the option
//   "Function_raw_tcc" and the debug flag "funind" are top-level [let]s
//   (kept alive in init_order.mbt).
// - [Util.delayed] values ([acc_inv_id], [ltof_ref], ...) are functions of
//   no argument; [Rocqlib.lib_ref] raises [@library.NotFoundRef] where
//   upstream raises [NotFoundRef] too. [make_eq]'s [assert false] on a
//   noncritical error aborts.
// - [funind_purify] restores the state on every catchable error and
//   re-raises it (aborts cannot be caught, as OCaml's critical exceptions
//   are not supposed to be).
// - [EConstr.binder_annot] lists ([decompose_lambda_n], [compose_lam],
//   [compose_prod]) are lists of [(@kernel.BinderAnnot, @kernel.Constr)].
// - [without_implicit_declarations f ()] is [without_implicit_declarations(f)]
//   (the trailing unit is applied by the callers).

///|
/// [Building_graph of exn]
pub suberror BuildingGraph {
  BuildingGraph(Error)
}

///|
/// [Defining_principle of exn]
pub suberror DefiningPrinciple {
  DefiningPrinciple(Error)
}

///|
/// [ToShow of exn]
pub suberror ToShow {
  ToShow(Error)
}

///|
/// [mk_prefix pre id]
fn mk_prefix(pre : String, id : String) -> String {
  pre + id
}

///|
/// [mk_rel_id]
pub fn mk_rel_id(id : String) -> String {
  mk_prefix("R_", id)
}

///|
/// [mk_correct_id]
pub fn mk_correct_id(id : String) -> String {
  @engine.add_suffix(mk_rel_id(id), "_correct")
}

///|
/// [mk_complete_id]
pub fn mk_complete_id(id : String) -> String {
  @engine.add_suffix(mk_rel_id(id), "_complete")
}

///|
/// [mk_equation_id]
pub fn mk_equation_id(id : String) -> String {
  @engine.add_suffix(id, "_equation")
}

///|
/// [fresh_id avoid s]
pub fn fresh_id(avoid : @list.List[String], s : String) -> String {
  @engine.next_ident_away_in_goal(
    @library.Global::env(),
    s,
    @sorted_set.SortedSet::from_iter(avoid.iter()),
  )
}

///|
/// [fresh_name avoid s]
pub fn fresh_name(avoid : @list.List[String], s : String) -> @kernel.Name {
  Name(fresh_id(avoid, s))
}

///|
/// [get_name avoid ?(default = "H") na]
pub fn get_name(
  avoid : @list.List[String],
  default~ : String = "H",
  na : @kernel.Name,
) -> @kernel.Name {
  match na {
    Anonymous => fresh_name(avoid, default)
    Name(n) => Name(n)
  }
}

///|
/// [array_get_start a]: [a] without its last element ([Array.init]'s
/// [Invalid_argument "Array.init"] on an empty array).
pub fn[A] array_get_start(a : Array[A]) -> Array[A] raise @clib.InvalidArgument {
  let n = a.length() - 1
  if n < 0 {
    raise @clib.InvalidArgument("Array.init")
  }
  Array::makei(n, i => a[i])
}

///|
/// [locate qid]
fn ifc_locate(qid : @library.Qualid) -> @kernel.GlobRef raise {
  @library.Nametab::locate(qid)
}

///|
/// [locate_ind ref]
pub fn locate_ind(r : @library.Qualid) -> @kernel.Inductive raise {
  match ifc_locate(r) {
    IndRef(x) => x
    _ => raise @clib.NotFound
  }
}

///|
/// [locate_constant ref]
pub fn locate_constant(r : @library.Qualid) -> @kernel.KerPair raise {
  match ifc_locate(r) {
    ConstRef(x) => x
    _ => raise @clib.NotFound
  }
}

///|
/// [locate_with_msg msg f x]
pub fn[A] locate_with_msg(
  msg : @lib.Pp,
  f : (@library.Qualid) -> A raise,
  x : @library.Qualid,
) -> A raise {
  f(x) catch {
    e if @lib.Loc::strip(e) is @clib.NotFound => @lib.user_err(msg)
    e => raise e
  }
}

///|
/// [filter_map filter f l]
pub fn[A, B] filter_map(
  filter : (A) -> Bool raise?,
  f : (A) -> B raise?,
  l : @list.List[A],
) -> @list.List[B] raise? {
  match l {
    Empty => @list.List([])
    More(e, tail=l) =>
      if filter(e) {
        // [f e :: it l]: the tail first
        let tl = filter_map(filter, f, l)
        @list.cons(f(e), tl)
      } else {
        filter_map(filter, f, l)
      }
  }
}

///|
/// [chop_rlambda_n n rt]
pub fn chop_rlambda_n(
  n : Int32,
  rt : @pretyping.GlobConstr,
) -> (
  @list.List[(@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?)],
  @pretyping.GlobConstr,
) raise {
  fn chop_lambda_n(
    acc : @list.List[
      (@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?),
    ],
    n : Int32,
    rt : @pretyping.GlobConstr,
  ) -> (
    @list.List[(@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?)],
    @pretyping.GlobConstr,
  ) raise {
    if n == 0 {
      (acc.rev(), rt)
    } else {
      match rt.get() {
        GLambda(name, _, _, t, b) =>
          chop_lambda_n(@list.cons((name, t, None), acc), n - 1, b)
        GLetIn(name, _, v, t, b) =>
          chop_lambda_n(@list.cons((name, v, t), acc), n - 1, b)
        _ => @lib.user_err(@lib.str("chop_rlambda_n: Not enough Lambdas"))
      }
    }
  }

  chop_lambda_n(@list.List([]), n, rt)
}

///|
/// [chop_rprod_n n rt]
pub fn chop_rprod_n(
  n : Int32,
  rt : @pretyping.GlobConstr,
) -> (@list.List[(@kernel.Name, @pretyping.GlobConstr)], @pretyping.GlobConstr) raise {
  fn chop_prod_n(
    acc : @list.List[(@kernel.Name, @pretyping.GlobConstr)],
    n : Int32,
    rt : @pretyping.GlobConstr,
  ) -> (
    @list.List[(@kernel.Name, @pretyping.GlobConstr)],
    @pretyping.GlobConstr,
  ) raise {
    if n == 0 {
      (acc.rev(), rt)
    } else {
      match rt.get() {
        GProd(name, _, _, t, b) =>
          chop_prod_n(@list.cons((name, t), acc), n - 1, b)
        _ => @lib.user_err(@lib.str("chop_rprod_n: Not enough products"))
      }
    }
  }

  chop_prod_n(@list.List([]), n, rt)
}

///|
/// [list_union_eq eq_fun l1 l2]
pub fn[A] list_union_eq(
  eq_fun : (A, A) -> Bool raise?,
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> @list.List[A] raise? {
  fn urec(l : @list.List[A]) -> @list.List[A] raise? {
    match l {
      Empty => l2
      More(a, tail=l) => {
        let mut found = false
        for b in l2 {
          if eq_fun(a, b) {
            found = true
            break
          }
        }
        if found {
          urec(l)
        } else {
          @list.cons(a, urec(l))
        }
      }
    }
  }

  urec(l1)
}

///|
/// [list_add_set_eq eq_fun x l]
pub fn[A] list_add_set_eq(
  eq_fun : (A, A) -> Bool raise?,
  x : A,
  l : @list.List[A],
) -> @list.List[A] raise? {
  for y in l {
    if eq_fun(x, y) {
      return l
    }
  }
  @list.cons(x, l)
}

///|
/// [rocq_constant s]
fn rocq_constant(s : String) -> @kernel.Constr raise {
  @engine.constr_of_monomorphic_global(
    @library.Global::env(),
    @library.lib_ref(s),
  )
}

///|
/// [find_reference sl s]
fn ifc_find_reference(sl : Array[String], s : String) -> @kernel.GlobRef raise {
  let dp = @kernel.DirPath::make(sl)
  @library.Nametab::locate(@library.make_qualid(dp, s))
}

///|
/// [eq ()]
pub fn eq() -> @kernel.Constr raise {
  @engine.of_constr(rocq_constant("core.eq.type"))
}

///|
/// [refl_equal ()]
pub fn refl_equal() -> @kernel.Constr raise {
  @engine.of_constr(rocq_constant("core.eq.refl"))
}

///|
/// [without_implicit_declarations f ()]: runs [f] with the implicit
/// arguments options off and the glob output paused, restoring both
/// afterwards ([Util.try_finally]).
pub fn without_implicit_declarations(f : () -> Unit raise) -> Unit raise {
  let old_implicit_args = @interp.is_implicit_args()
  let old_strict_implicit_args = @interp.is_strict_implicit_args()
  let old_contextual_implicit_args = @interp.is_contextual_implicit_args()
  let reset = () => {
    @interp.make_implicit_args(old_implicit_args)
    @interp.make_strict_implicit_args(old_strict_implicit_args)
    @interp.make_contextual_implicit_args(old_contextual_implicit_args)
    @interp.pop_output()
  }
  @interp.make_implicit_args(false)
  @interp.make_strict_implicit_args(false)
  @interp.make_contextual_implicit_args(false)
  @interp.pause()
  f() catch {
    e => {
      reset()
      raise e
    }
  }
  reset()
}

///|
/// [full_detype_flags ()]
fn full_detype_flags() -> @pretyping.DetypeFlags {
  let flags = @pretyping.DetypeFlags::current()
  @pretyping.DetypeFlags::make_raw({ ..flags, universes: true, })
}

///|
/// [full_extern_flags ()]
fn full_extern_flags() -> @pretyping.ExternFlags {
  let flags = @pretyping.ExternFlags::current()
  let flags = @pretyping.ExternFlags::make_raw(flags)
  { ..flags, depth: None, }
}

///|
/// [extern_env_full_printing ()]
pub fn extern_env_full_printing() -> @interp.ExternEnv {
  @interp.empty_extern_env(flags=full_extern_flags())
}

///|
/// [full_printing_flags ()]
pub fn full_printing_flags() -> @pretyping.PrintingFlags {
  { detype: full_detype_flags(), extern_: full_extern_flags(), }
}

///|
/// [function_info]
pub(all) struct FunctionInfo {
  function_constant : @kernel.KerPair
  graph_ind : @kernel.Inductive
  equation_lemma : @kernel.KerPair?
  correctness_lemma : @kernel.KerPair?
  completeness_lemma : @kernel.KerPair?
  rect_lemma : @kernel.KerPair?
  rec_lemma : @kernel.KerPair?
  prop_lemma : @kernel.KerPair?
  sprop_lemma : @kernel.KerPair?
  /// Has this function been defined using general recursive definition
  is_general : Bool
}

///|
/// [from_function]
let from_function : Ref[@sorted_map.SortedMap[@kernel.KerPair, FunctionInfo]] = @library.Summary::ref_(
  name="functions_db_fn",
  @sorted_map.SortedMap::empty(),
)

///|
/// [from_graph]
let from_graph : Ref[@sorted_map.SortedMap[@kernel.Inductive, FunctionInfo]] = @library.Summary::ref_(
  name="functions_db_gr",
  @sorted_map.SortedMap::empty(),
)

///|
/// [cache_Function finfos]
fn cache_function(finfos : FunctionInfo) -> Unit {
  from_function.val = from_function.val.insert(finfos.function_constant, finfos)
  from_graph.val = from_graph.val.insert(finfos.graph_ind, finfos)
}

///|
/// [Option.Smart.map]
fn[A] option_smart_map(f : (A) -> A, x : A?) -> A? {
  match x {
    None => x
    Some(y) => {
      let y2 = f(y)
      if physical_equal(y, y2) {
        x
      } else {
        Some(y2)
      }
    }
  }
}

///|
/// [==] on optional names, as [Option.Smart.map] returns the same option
/// when nothing changed.
fn option_phys_eq(x : @kernel.KerPair?, y : @kernel.KerPair?) -> Bool {
  match (x, y) {
    (None, None) => true
    (Some(a), Some(b)) => physical_equal(a, b)
    _ => false
  }
}

///|
/// [subst_Function (subst, finfos)]
fn subst_function(
  subst : @kernel.Substitution,
  finfos : FunctionInfo,
) -> FunctionInfo {
  let do_subst_con = c => @kernel.subst_constant(subst, c)
  let do_subst_ind = i => @kernel.subst_ind(subst, i)
  let function_constant2 = do_subst_con(finfos.function_constant)
  let graph_ind2 = do_subst_ind(finfos.graph_ind)
  let equation_lemma2 = option_smart_map(do_subst_con, finfos.equation_lemma)
  let correctness_lemma2 = option_smart_map(
    do_subst_con,
    finfos.correctness_lemma,
  )
  let completeness_lemma2 = option_smart_map(
    do_subst_con,
    finfos.completeness_lemma,
  )
  let rect_lemma2 = option_smart_map(do_subst_con, finfos.rect_lemma)
  let rec_lemma2 = option_smart_map(do_subst_con, finfos.rec_lemma)
  let prop_lemma2 = option_smart_map(do_subst_con, finfos.prop_lemma)
  let sprop_lemma2 = option_smart_map(do_subst_con, finfos.sprop_lemma)
  if physical_equal(function_constant2, finfos.function_constant) &&
    physical_equal(graph_ind2, finfos.graph_ind) &&
    option_phys_eq(equation_lemma2, finfos.equation_lemma) &&
    option_phys_eq(correctness_lemma2, finfos.correctness_lemma) &&
    option_phys_eq(completeness_lemma2, finfos.completeness_lemma) &&
    option_phys_eq(rect_lemma2, finfos.rect_lemma) &&
    option_phys_eq(rec_lemma2, finfos.rec_lemma) &&
    option_phys_eq(prop_lemma2, finfos.prop_lemma) &&
    option_phys_eq(sprop_lemma2, finfos.sprop_lemma) {
    finfos
  } else {
    {
      function_constant: function_constant2,
      graph_ind: graph_ind2,
      equation_lemma: equation_lemma2,
      correctness_lemma: correctness_lemma2,
      completeness_lemma: completeness_lemma2,
      rect_lemma: rect_lemma2,
      rec_lemma: rec_lemma2,
      prop_lemma: prop_lemma2,
      sprop_lemma: sprop_lemma2,
      is_general: finfos.is_general,
    }
  }
}

///|
/// [discharge_Function finfos]
fn discharge_function(finfos : FunctionInfo) -> FunctionInfo? {
  Some(finfos)
}

///|
/// [pr_ocst env sigma c]
fn pr_ocst(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  c : @kernel.KerPair?,
) -> @lib.Pp raise {
  match c {
    None => @lib.mt()
    Some(v) => @engine.pr_global_env(env, ConstRef(v))
  }
}

///|
/// [pr_info env sigma f_info]
pub fn pr_info(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f_info : FunctionInfo,
) -> @lib.Pp raise {
  // OCaml evaluates the operands of [++] right to left
  let graph_ind = @printing.pr_global_env(
    @engine.vars_of_env(env),
    IndRef(f_info.graph_ind),
  )
  let prop = pr_ocst(env, sigma, f_info.prop_lemma)
  let rec_ = pr_ocst(env, sigma, f_info.rec_lemma)
  let rect = pr_ocst(env, sigma, f_info.rect_lemma)
  let correctness = pr_ocst(env, sigma, f_info.correctness_lemma)
  let completeness = pr_ocst(env, sigma, f_info.completeness_lemma)
  let equation = pr_ocst(env, sigma, f_info.equation_lemma)
  let fun_type = @printing.pr_lconstr_env(
    env,
    sigma,
    @kernel.type_of_global_in_context(env, ConstRef(f_info.function_constant)).0,
  ) catch {
    e if @lib.CErrors::noncritical(e) => @lib.mt()
    e => raise e
  }
  let fun_const = @engine.pr_global_env(env, ConstRef(f_info.function_constant))
  @lib.str("function_constant := ") +
  fun_const +
  @lib.fnl() +
  @lib.str("function_constant_type := ") +
  fun_type +
  @lib.fnl() +
  @lib.str("equation_lemma := ") +
  equation +
  @lib.fnl() +
  @lib.str("completeness_lemma :=") +
  completeness +
  @lib.fnl() +
  @lib.str("correctness_lemma := ") +
  correctness +
  @lib.fnl() +
  @lib.str("rect_lemma := ") +
  rect +
  @lib.fnl() +
  @lib.str("rec_lemma := ") +
  rec_ +
  @lib.fnl() +
  @lib.str("prop_lemma := ") +
  prop +
  @lib.fnl() +
  @lib.str("graph_ind := ") +
  graph_ind +
  @lib.fnl()
}

///|
/// [pr_table env sigma tb] (the local printer)
fn pr_table_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tb : @sorted_map.SortedMap[@kernel.KerPair, FunctionInfo],
) -> @lib.Pp raise {
  let l = tb.fold(init=@list.List([]), (acc, _k, v) => @list.cons(v, acc))
  prlist_with_sep_r(@lib.fnl, x => pr_info(env, sigma, x), l)
}

///|
/// [in_Function]
let in_function : (FunctionInfo) -> @library.Obj = @library.declare_object(
  @library.superglobal_object(
    "FUNCTIONS_DB",
    cache=finfos => cache_function(finfos),
    subst=Some((s, finfos) => subst_function(s, finfos)),
    discharge=finfos => discharge_function(finfos),
  ),
)

///|
/// [find_or_none id]
fn find_or_none(id : String) -> @kernel.KerPair? raise {
  let r = @library.Nametab::locate(@library.qualid_of_ident(id)) catch {
    e if @lib.Loc::strip(e) is @clib.NotFound => return None
    e => raise e
  }
  match r {
    ConstRef(c) => Some(c)
    _ => @lib.anomaly(@lib.str("Not a constant."))
  }
}

///|
/// [find_Function_infos f]
pub fn find_function_infos(f : @kernel.KerPair) -> FunctionInfo? {
  from_function.val.get(f)
}

///|
/// [find_Function_of_graph ind]
pub fn find_function_of_graph(ind : @kernel.Inductive) -> FunctionInfo? {
  from_graph.val.get(ind)
}

///|
/// [update_Function finfo]
pub fn update_function(finfo : FunctionInfo) -> Unit raise {
  @library.Lib::add_leaf(in_function(finfo))
}

///|
/// [add_Function is_general f]
pub fn add_function(is_general : Bool, f : @kernel.KerPair) -> Unit raise {
  let f_id = f.get_label()
  // OCaml evaluates the [let ... and ...] bindings right to left
  let graph_ind = match
    @library.Nametab::locate(@library.qualid_of_ident(mk_rel_id(f_id))) {
    IndRef(ind) => ind
    _ => @lib.anomaly(@lib.str("Not an inductive."))
  }
  let sprop_lemma = find_or_none(@engine.add_suffix(f_id, "_sind"))
  let prop_lemma = find_or_none(@engine.add_suffix(f_id, "_ind"))
  let rec_lemma = find_or_none(@engine.add_suffix(f_id, "_rec"))
  let rect_lemma = find_or_none(@engine.add_suffix(f_id, "_rect"))
  let completeness_lemma = find_or_none(mk_complete_id(f_id))
  let correctness_lemma = find_or_none(mk_correct_id(f_id))
  let equation_lemma = find_or_none(mk_equation_id(f_id))
  let finfos = {
    function_constant: f,
    equation_lemma,
    completeness_lemma,
    correctness_lemma,
    rect_lemma,
    rec_lemma,
    prop_lemma,
    sprop_lemma,
    graph_ind,
    is_general,
  }
  update_function(finfos)
}

///|
/// [pr_table env sigma]
pub fn pr_table(env : @kernel.Env, sigma : @engine.EvarMap) -> @lib.Pp raise {
  pr_table_of(env, sigma, from_function.val)
}

// Debugging

///|
/// [let { Goptions.get = do_rewrite_dependent } =
///  Goptions.declare_bool_option_and_ref
///  ~key:["Functional"; "Induction"; "Rewrite"; "Dependent"] ~value:true ()]
let ifc_do_rewrite_dependent : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Functional", "Induction", "Rewrite", "Dependent"],
  value=true,
) catch {
  e => abort("Indfun_common: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [do_rewrite_dependent ()]
pub fn do_rewrite_dependent() -> Bool {
  (ifc_do_rewrite_dependent.get)()
}

///|
/// [observe_flag, observe = CDebug.create_full ~name:"funind" ()]
let ifc_observe_full : (@lib.CDebugFlag, @lib.CDebugT) = @lib.CDebug::create_full(
  name="funind",
) catch {
  _ => abort("Indfun_common: the debug name funind is already used")
}

///|
/// [observe]
pub fn observe(pp : () -> @lib.Pp raise) -> Unit raise {
  (ifc_observe_full.1)(pp)
}

///|
/// [do_observe ()]
pub fn do_observe() -> Bool {
  @lib.CDebug::get_flag(ifc_observe_full.0)
}

///|
/// [Stack.Empty] (raised by [Stack.pop] on an empty stack)
priv suberror IfcStackEmpty

///|
impl Show for IfcStackEmpty with fn output(_, logger) {
  logger.write_string("Stdlib.Stack.Empty")
}

///|
/// [debug_queue]
let debug_queue : Array[(@lib.Pp, @lib.Pp)] = []

///|
/// [print_debug_queue b e]
fn print_debug_queue(b : Bool, e : Error) -> Unit {
  if debug_queue.length() > 0 {
    let (lmsg, goal) = debug_queue.unsafe_pop()
    if b {
      @lib.Feedback::msg_debug(
        @lib.hov(
          1,
          lmsg +
          (@lib.str(" raised exception ") + @lib.CErrors::print(e)) +
          @lib.str(" on goal") +
          @lib.fnl() +
          goal,
        ),
      )
    } else {
      @lib.Feedback::msg_debug(
        @lib.hov(
          1,
          @lib.str(" from ") + lmsg + @lib.str(" on goal") + @lib.fnl() + goal,
        ),
      )
    }
  }
}

///|
/// [do_observe_tac ~header s tac]
fn do_observe_tac(
  header~ : @lib.Pp,
  s : (@kernel.Env, @engine.EvarMap) -> @lib.Pp raise,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let goal = @printing.debug_pr_goal(gl)
    let (env, sigma) = (gl.env(), gl.sigma())
    let s = s(env, sigma)
    let lmsg = @lib.seq([header, @lib.str(" : ") + s])
    @engine.tcl_bind(
      @engine.tcl_lift(
        @engine.NonLogical::make(() => @lib.Feedback::msg_debug(s + @lib.fnl())),
      ),
      _ => {
        @engine.tcl_or(
          {
            debug_queue.push((lmsg, goal))
            @engine.tcl_bind(tac, v => {
              if debug_queue.pop() is None {
                raise IfcStackEmpty
              }
              @engine.tcl_unit(v)
            })
          },
          exn => {
            if debug_queue.length() > 0 {
              print_debug_queue(true, exn)
            }
            @engine.tcl_zero(exn)
          },
        )
      },
    )
  })
}

///|
/// [observe_tac ~header s tac]
pub fn observe_tac(
  header~ : @lib.Pp,
  s : (@kernel.Env, @engine.EvarMap) -> @lib.Pp raise,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  if do_observe() {
    do_observe_tac(header~, s, tac)
  } else {
    tac
  }
}

///|
/// [let { Goptions.get = is_strict_tcc } =
///  Goptions.declare_bool_option_and_ref ~key:["Function_raw_tcc"]
///  ~value:false ()]
let ifc_is_strict_tcc : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Function_raw_tcc"],
  value=false,
) catch {
  e => abort("Indfun_common: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [is_strict_tcc ()]
pub fn is_strict_tcc() -> Bool {
  (ifc_is_strict_tcc.get)()
}

///|
/// [jmeq ()]
pub fn jmeq() -> @kernel.Constr raise {
  try {
    @library.check_required_library(@library.jmeq_module_name)
    @engine.of_constr(
      @engine.constr_of_monomorphic_global(
        @library.Global::env(),
        @library.lib_ref("core.JMeq.type"),
      ),
    )
  } catch {
    e if @lib.CErrors::noncritical(e) => raise ToShow(e)
    e => raise e
  }
}

///|
/// [jmeq_refl ()]
pub fn jmeq_refl() -> @kernel.Constr raise {
  try {
    @library.check_required_library(@library.jmeq_module_name)
    @engine.of_constr(
      @engine.constr_of_monomorphic_global(
        @library.Global::env(),
        @library.lib_ref("core.JMeq.refl"),
      ),
    )
  } catch {
    e if @lib.CErrors::noncritical(e) => raise ToShow(e)
    e => raise e
  }
}

///|
/// [h_intros l]
pub fn h_intros(l : @list.List[String]) -> @engine.Tactic[Unit] {
  @tactics.tcl_map(x => @tactics.Simple::intro(x), l)
}

///|
/// [h_id]
pub let h_id : String = "h"

///|
/// [hrec_id]
pub let hrec_id : String = "hrec"

///|
/// [well_founded ()]
pub fn well_founded() -> @kernel.Constr raise {
  @engine.of_constr(rocq_constant("core.wf.well_founded"))
}

///|
/// [acc_rel ()]
pub fn acc_rel() -> @kernel.Constr raise {
  @engine.of_constr(rocq_constant("core.wf.acc"))
}

///|
/// [acc_inv_id ()]
pub fn acc_inv_id() -> @kernel.Constr raise {
  @engine.of_constr(rocq_constant("core.wf.acc_inv"))
}

///|
/// [well_founded_ltof ()]
pub fn well_founded_ltof() -> @kernel.Constr raise {
  @engine.of_constr(rocq_constant("num.nat.well_founded_ltof"))
}

///|
/// [ltof_ref ()]
pub fn ltof_ref() -> @kernel.GlobRef raise {
  ifc_find_reference(["Stdlib", "Arith", "Wf_nat"], "ltof")
}

///|
/// [make_eq ()]
pub fn make_eq() -> @kernel.Constr {
  @engine.of_constr(
    @engine.constr_of_monomorphic_global(
      @library.Global::env(),
      @library.lib_ref("core.eq.type"),
    ),
  ) catch {
    _ => abort("Indfun_common.make_eq: assert false")
  }
}

///|
/// [evaluable_of_global_reference r]
pub fn evaluable_of_global_reference(
  r : @kernel.GlobRef,
) -> @pretyping.EvaluableRef {
  match r {
    ConstRef(sp) => EvalConstRef(sp)
    VarRef(id) => EvalVarRef(id)
    _ => abort("Indfun_common.evaluable_of_global_reference: assert false")
  }
}

///|
/// [list_rewrite rev eqs]
pub fn list_rewrite(
  rev : Bool,
  eqs : @list.List[(@kernel.Constr, Bool)],
) -> @engine.Tactic[Unit] {
  let eqs = if rev { eqs.rev() } else { eqs }
  @tactics.tcl_repeat(
    eqs
    .rev()
    .fold(init=@tactics.tcl_fail(@lib.mt()), (i, eb) => {
      let (eq, b) = eb
      @tactics.tcl_orelse(
        if b {
          @tactics.rewrite_lr(eq)
        } else {
          @tactics.rewrite_rl(eq)
        },
        i,
      )
    }),
  )
}

///|
/// [decompose_lambda_n sigma n c]
pub fn decompose_lambda_n(
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) raise {
  if n < 0 {
    @lib.user_err(
      @lib.str("decompose_lambda_n: integer parameter must be positive"),
    )
  }
  fn lamdec_rec(l, n : Int32, c : @kernel.Constr) raise {
    if n == 0 {
      (l, c)
    } else {
      match @engine.kind(sigma, c) {
        Lambda(x, t, c) => lamdec_rec(@list.cons((x, t), l), n - 1, c)
        Cast(c, _, _) => lamdec_rec(l, n, c)
        _ =>
          @lib.user_err(@lib.str("decompose_lambda_n: not enough abstractions"))
      }
    }
  }

  lamdec_rec(@list.List([]), n, c)
}

///|
/// [lamn n env b]
fn lamn(
  n : Int32,
  env : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  b : @kernel.Constr,
) -> @kernel.Constr {
  match (n, env) {
    (0, _) => b
    (n, More((v, t), tail=l)) => lamn(n - 1, l, @engine.mk_lambda(v, t, b))
    _ => abort("Indfun_common.lamn: assert false")
  }
}

///|
/// [compose_lam l b]: [compose_lam [xn:Tn;..;x1:T1] b = [x1:T1]..[xn:Tn]b]
pub fn compose_lam(
  l : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  b : @kernel.Constr,
) -> @kernel.Constr {
  lamn(l.length(), l, b)
}

///|
/// [prodn n env b]
fn prodn(
  n : Int32,
  env : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  b : @kernel.Constr,
) -> @kernel.Constr {
  match (n, env) {
    (0, _) => b
    (n, More((v, t), tail=l)) => prodn(n - 1, l, @engine.mk_prod(v, t, b))
    _ => abort("Indfun_common.prodn: assert false")
  }
}

///|
/// [compose_prod l b]: [compose_prod [xn:Tn;..;x1:T1] b = (x1:T1)..(xn:Tn)b]
pub fn compose_prod(
  l : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  b : @kernel.Constr,
) -> @kernel.Constr {
  prodn(l.length(), l, b)
}

///|
/// [tcc_lemma_value]
pub(all) enum TccLemmaValue {
  Undefined
  Value(@kernel.Constr)
  NotNeeded
}

///|
/// [funind_purify f x]: we only "purify" on exceptions.
pub fn[A, B] funind_purify(f : (A) -> B raise, x : A) -> B raise {
  let st = @vernac.freeze_full_state()
  f(x) catch {
    e => {
      @vernac.unfreeze_full_state(st)
      raise e
    }
  }
}
