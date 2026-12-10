// Port of plugins/ltac/tacinterp.ml: the Ltac interpreter.
//
// The module is split into tacinterp.mbt (values, traces, error catching,
// interpretation of identifiers, hypotheses, integers, references,
// occurrences and clauses), tacinterp_part2.mbt (terms, reduction
// expressions, messages, intro patterns, bindings, match rules),
// tacinterp_part3.mbt (generic arguments and the interpreter proper:
// [val_interp], [eval_tactic_ist], [interp_tacarg], [interp_app], matches
// and the atomic tactics) and tacinterp_part4.mbt (entry points, [Value]
// FFI, [hide_interp] and the registrations of the [let ()] blocks).
//
// Deviations:
// * [Tacinterp.Value] extends the namespace [Value] of taccoerce.mbt.
// * [Tacinterp.Register.register_interp0] is [register_interp0]; an
//   [interp_fun] is uncurried ([(ist, v) => ..]). The [Register(InterpObj)]
//   table is a [@pretyping.GenRegister] of erased functions interpreting a
//   globalized generic argument into a toplevel value ([Val.t]); the typed
//   [interp_genarg] projects the value back with [val_tag (topwit wit)].
//   The recursion of [interp_genarg] over [ListArg]/[OptArg]/[PairArg] is
//   done on the structural view of the generic argument
//   ([GenericArgument::view]), and builds the values of lists, options and
//   pairs as [Val.inject] does ([Val.typ_list], [typ_opt], [typ_pair]).
// * [tacvalue_v] (the constructor added to [Tacarg.tacvalue] by
//   [Tacarg.Internal.define_tacvalue]) is the private enum
//   [TinterpTacvalueV]; [appl] is [TinterpAppl]. [VRec] holds a [Ref].
// * [Exninfo]: locations are carried by the errors ([update_loc] uses
//   [Loc::get_loc]/[Loc::add_loc]); the [ltac_trace_info] of an error is
//   read and written with [ltac_trace_get]/[ltac_trace_set]
//   (ltac_trace_info.mbt); [Exninfo.reify] infos (backtraces) are dropped.
//   [Proofview.tclZERO ~info e] is [tcl_zero(e)] (the location is in [e]).
// * [Not_found] is [@library.NotFound] where callers catch it
//   ([try_interp_ltac_var] raises it when the variable is unbound); the
//   handlers look through [LocatedError] ([Loc::strip]).
// * Lazy messages given to [Proofview.Trace.name_tactic] and the call
//   names given to [Profile_tactic.do_profile_gen] are non-raising in the
//   engine: if the printer raises, the message is the printed error.
// * [Control.check_for_interrupt] raises [Break] when an interrupt was
//   requested (as OCaml raises [Sys.Break]).
// * [Id.of_string] checks the validity of identifiers as OCaml does
//   ([Unicode.ident_refutation]).
// * [Id.Map.fold]/[Id.Map.bindings] iterate in OCaml's order
//   ([id_map_bindings]) where the order is observable (printers); maps built
//   by folds use the MoonBit order.
// * OCaml's right-to-left evaluation of function/constructor arguments and
//   of tuple components is followed where both sides may raise (e.g.
//   [interp_hyp_location], [read_match_goal_hyps], [TacThen]).

// Values ----------------------------------------------------------------------

///|
/// [appl]: abstract application, to print ltac functions.
priv enum TinterpAppl {
  /// For generic applications: nothing is printed
  UnnamedAppl
  /// For calls to global constants, some may alias other.
  GlbAppl(@list.List[(@kernel.KerName, @list.List[@pretyping.Val])])
}

///|
/// [tacvalue_v]
priv enum TinterpTacvalueV {
  VFun(
    TinterpAppl,
    LtacTrace,
    @lib.Loc?,
    @sorted_map.SortedMap[String, @pretyping.Val],
    @list.List[@kernel.Name],
    GlobTacticExpr,
  )
  VRec(Ref[@sorted_map.SortedMap[String, @pretyping.Val]], GlobTacticExpr)
}

///|
/// [let (of_tacvalue_v, to_tacvalue_v) = Tacarg.Internal.define_tacvalue ()]
let tinterp_tacvalue_v : (
  (TinterpTacvalueV) -> TacValue,
  (TacValue) -> TinterpTacvalueV,
) = TacargInternal::define_tacvalue()

///|
fn tinterp_of_tacvalue_v(v : TinterpTacvalueV) -> TacValue {
  (tinterp_tacvalue_v.0)(v)
}

///|
fn tinterp_to_tacvalue_v(v : TacValue) -> TinterpTacvalueV {
  (tinterp_tacvalue_v.1)(v)
}

///|
/// [to_tacvalue_val v]
fn tinterp_to_tacvalue_val(v : @pretyping.Val) -> TinterpTacvalueV? {
  match Value::to_tacvalue(v) {
    None => None
    Some(t) => Some(tinterp_to_tacvalue_v(t))
  }
}

///|
/// [of_tacvalue_val v]
fn tinterp_of_tacvalue_val(v : TinterpTacvalueV) -> @pretyping.Val {
  Value::of_tacvalue(tinterp_of_tacvalue_v(v))
}

///|
/// The base value type of a toplevel generic type ([Val.Base t] of
/// [val_tag wit]; other tags are [assert false] upstream).
fn[A] tinterp_base_typ_id(
  wit : @pretyping.AbstractArgumentType[A, @pretyping.TLevel],
) -> Int32 {
  match @pretyping.Geninterp::val_tag(wit).repr() {
    VBase(_, id) => id
    _ => abort("Assert_failure: Tacinterp (not used in this module)")
  }
}

///|
/// [has_type v wit]
fn[A] tinterp_has_type(
  v : @pretyping.Val,
  wit : @pretyping.AbstractArgumentType[A, @pretyping.TLevel],
) -> Bool {
  v.typ_id() == tinterp_base_typ_id(wit)
}

///|
/// [in_gen wit v]
fn[A] tinterp_in_gen(
  wit : @pretyping.AbstractArgumentType[A, @pretyping.TLevel],
  v : A,
) -> @pretyping.Val {
  ignore(tinterp_base_typ_id(wit))
  @pretyping.Geninterp::val_inject(@pretyping.Geninterp::val_tag(wit), v)
}

///|
/// [out_gen wit v]
fn[A] tinterp_out_gen(
  wit : @pretyping.AbstractArgumentType[A, @pretyping.TLevel],
  v : @pretyping.Val,
) -> A {
  ignore(tinterp_base_typ_id(wit))
  match
    @pretyping.Geninterp::val_project(@pretyping.Geninterp::val_tag(wit), v) {
    Some(x) => x
    None => abort("Assert_failure: Tacinterp.out_gen")
  }
}

///|
/// [pr_argument_type arg]
fn tinterp_pr_argument_type(arg : @pretyping.Val) -> @lib.Pp {
  @lib.str(arg.typ_repr())
}

///|
/// [push_appl appl args]
fn tinterp_push_appl(
  appl : TinterpAppl,
  args : @list.List[@pretyping.Val],
) -> TinterpAppl {
  match appl {
    UnnamedAppl => UnnamedAppl
    GlbAppl(l) => GlbAppl(l.map(hvs => (hvs.0, hvs.1.concat(args))))
  }
}

///|
/// [pr_generic arg]
fn tinterp_pr_generic(arg : @pretyping.Val) -> @lib.Pp raise {
  let env = @library.Global::env()
  let pv = pr_value(env, @engine.EvarMap::from_env(env), ltop, arg)
  @lib.str("<") +
  tinterp_pr_argument_type(arg) +
  @lib.str(":(") +
  pv +
  @lib.str(")>")
}

///|
/// [pr_appl h vs]
fn tinterp_pr_appl(
  h : @kernel.KerName,
  vs : @list.List[@pretyping.Val],
) -> @lib.Pp raise {
  let pvs = prlist_with_sep_r(@lib.spc, tinterp_pr_generic, vs)
  pr_ltac_constant(h) + @lib.spc() + pvs
}

///|
/// A lazy message for the engine (which takes non-raising messages): the
/// printed error if the printer raises.
fn tinterp_lazy_msg(f : () -> @lib.Pp raise) -> () -> @lib.Pp {
  () => f() catch { e => @lib.CErrors::print(e) }
}

///|
/// [name_with_list appl t]
fn[A] tinterp_name_with_list(
  appl : @list.List[(@kernel.KerName, @list.List[@pretyping.Val])],
  t : @engine.Tactic[A],
) -> @engine.Tactic[A] {
  match appl {
    Empty => t
    More((h, vs), tail=l) =>
      @engine.PvTrace::name_tactic(
        tinterp_lazy_msg(() => tinterp_pr_appl(h, vs)),
        tinterp_name_with_list(l, t),
      )
  }
}

///|
/// [name_if_glob appl t]
fn[A] tinterp_name_if_glob(
  appl : TinterpAppl,
  t : @engine.Tactic[A],
) -> @engine.Tactic[A] {
  match appl {
    UnnamedAppl => t
    GlbAppl(l) => tinterp_name_with_list(l, t)
  }
}

///|
/// [combine_appl appl1 appl2]
fn tinterp_combine_appl(
  appl1 : TinterpAppl,
  appl2 : TinterpAppl,
) -> TinterpAppl {
  match (appl1, appl2) {
    (UnnamedAppl, a) | (a, UnnamedAppl) => a
    (GlbAppl(l1), GlbAppl(l2)) => GlbAppl(l2.concat(l1))
  }
}

///|
/// [Id.Map.is_empty]-guarded printing of the environment of a closure
/// ([pr_env] of [pr_tacvalue]).
fn tinterp_pr_tacvalue_env(
  env : @kernel.Env,
  ids : @sorted_map.SortedMap[String, @pretyping.Val],
) -> @lib.Pp raise {
  if ids.is_empty() {
    @lib.mt()
  } else {
    // [Id.Map.fold (fun id c pp -> cut () ++ .. ++ pp) ids (mt ())]
    let mut pp = @lib.mt()
    for b in @kernel.id_map_bindings(ids) {
      let (id, c) = b
      let pv = pr_value(env, @engine.EvarMap::from_env(env), ltop, c)
      pp = @lib.cut() + @lib.str(id) + @lib.str(" := ") + pv + pp
    }
    @lib.cut() + @lib.str("where") + pp
  }
}

///|
/// [pr_tacvalue env v]
fn tinterp_pr_tacvalue(env : @kernel.Env, v : TacValue) -> @lib.Pp raise {
  match tinterp_to_tacvalue_v(v) {
    VFun(_, _, loc, ids, l, tac) => {
      let tac = if l.is_empty() {
        tac
      } else {
        @lib.CAst::make(TacFun((l, tac)), loc?)
      }
      let penv = tinterp_pr_tacvalue_env(env, ids)
      @lib.v(0, @lib.hov(0, pr_glob_tactic(env, tac)) + penv)
    }
    VRec(_, _) => @lib.str("<tactic closure>")
  }
}

// Debug -----------------------------------------------------------------------

///|
/// [debug]: debug reference.
let tinterp_debug : Ref[DebugInfo] = Ref(DebugOff)

///|
/// [set_debug pos]: sets the debugger on or off.
pub fn set_debug(d : DebugInfo) -> Unit {
  tinterp_debug.val = d
}

///|
/// [get_debug ()]: the state of debug; disabled in worker processes.
pub fn get_debug() -> DebugInfo {
  if @lib.Flags::async_proofs_is_worker() {
    DebugOff
  } else {
    tinterp_debug.val
  }
}

///|
/// [log_trace]
let tinterp_log_trace : Ref[Bool] = Ref(false)

///|
/// [is_traced ()]
fn tinterp_is_traced() -> Bool {
  tinterp_log_trace.val ||
  tinterp_debug.val != DebugOff ||
  @engine.get_profiling()
}

///|
/// [name_vfun appl vle]: more naming applications.
fn tinterp_name_vfun(
  appl : TinterpAppl,
  vle : @pretyping.Val,
) -> @pretyping.Val {
  match tinterp_to_tacvalue_val(vle) {
    Some(VFun(appl0, trace, loc, lfun, vars, t)) =>
      tinterp_of_tacvalue_val(
        VFun(tinterp_combine_appl(appl0, appl), trace, loc, lfun, vars, t),
      )
    Some(VRec(_, _)) | None => vle
  }
}

///|
/// [f_avoid_ids]: ids inherited from the call context (needed to get fresh
/// ids).
pub let f_avoid_ids : @clib.DynTag[@sorted_set.SortedSet[String]] = TacStore::field(
  "f_avoid_ids",
)

///|
/// [f_debug]
pub let f_debug : @clib.DynTag[DebugInfo] = TacStore::field("f_debug")

///|
/// [f_trace]
let tinterp_f_trace : @clib.DynTag[LtacTrace] = TacStore::field("f_trace")

///|
/// [f_loc]
let tinterp_f_loc : @clib.DynTag[@lib.Loc] = TacStore::field("f_loc")

///|
/// [add_extra_trace trace extra]
fn tinterp_add_extra_trace(trace : LtacTrace, extra : TacStore) -> TacStore {
  extra.set(tinterp_f_trace, trace)
}

///|
fn tinterp_empty_trace() -> LtacTrace {
  (@list.List([]), @list.List([]))
}

///|
/// [extract_trace ist]
fn tinterp_extract_trace(ist : InterpSign) -> LtacTrace {
  if tinterp_is_traced() {
    match ist.extra.get(tinterp_f_trace) {
      None => tinterp_empty_trace()
      Some(trace) => trace
    }
  } else {
    tinterp_empty_trace()
  }
}

///|
/// [add_extra_loc loc extra]
fn tinterp_add_extra_loc(loc : @lib.Loc?, extra : TacStore) -> TacStore {
  match loc {
    None => extra
    Some(loc) => extra.set(tinterp_f_loc, loc)
  }
}

///|
/// [extract_loc ist]
pub fn extract_loc(ist : InterpSign) -> @lib.Loc? {
  ist.extra.get(tinterp_f_loc)
}

///|
/// [ensure_loc loc ist]
fn tinterp_ensure_loc(loc : @lib.Loc?, ist : InterpSign) -> InterpSign {
  match loc {
    None => ist
    Some(loc) =>
      match extract_loc(ist) {
        None => { ..ist, extra: ist.extra.set(tinterp_f_loc, loc), }
        Some(_) => ist
      }
  }
}

///|
/// [print_top_val env sigma v]
fn tinterp_print_top_val(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @lib.Pp raise {
  pr_value(env, sigma, ltop, v) catch {
    e if @lib.CErrors::noncritical(e) => @lib.str("_")
    e => raise e
  }
}

///|
/// [name_env]
fn tinterp_name_env() -> @engine.Tactic[(@kernel.Env, @engine.EvarMap)] {
  @engine.tcl_bind(@engine.Goal::goals(), gls => {
    match gls {
      More(gl, tail=Empty) =>
        @engine.tcl_bind(gl, gl => @engine.tcl_unit((gl.env(), gl.sigma())))
      _ =>
        @engine.tcl_bind(@engine.tcl_env(), env => {
          @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
            @engine.tcl_unit((env, sigma))
          })
        })
    }
  })
}

// Error catching ----------------------------------------------------------------

///|
/// [catching_error call_trace fail (e, info)]: [fail] receives the error,
/// whose Ltac trace ([ltac_trace_info]) has been updated.
fn[T] tinterp_catching_error(
  call_trace : LtacStack,
  fail : (Error) -> T raise,
  e : Error,
) -> T raise {
  let inner_trace = match ltac_trace_get(e) {
    None => @list.List([])
    Some(t) => t
  }
  if call_trace.is_empty() && inner_trace.is_empty() {
    fail(e)
  } else {
    // preserved invariant
    if !@lib.CErrors::noncritical(e) {
      abort("Assert_failure: Tacinterp.catching_error")
    }
    let inner_trace = inner_trace.filter(i => {
      !call_trace.any(j => physical_equal(i, j))
    })
    let new_trace = inner_trace.concat(call_trace)
    ltac_trace_set(e, new_trace)
    fail(e)
  }
}

///|
/// [update_loc loc (e, info)]
fn tinterp_update_loc(loc : @lib.Loc, e : Error) -> Error {
  let eloc = @lib.Loc::get_loc(e)
  if @lib.Loc::finer(eloc, Some(loc)) {
    e
  } else {
    // eloc missing or refers to inside of Ltac function
    @lib.Loc::add_loc(e, loc)
  }
}

///|
/// [catch_error_with_trace_loc loc call_trace f x]
fn[A, B] tinterp_catch_error_with_trace_loc(
  loc : @lib.Loc?,
  call_trace : LtacStack,
  f : (A) -> B raise,
  x : A,
) -> B raise {
  f(x) catch {
    e if @lib.CErrors::noncritical(e) => {
      let e = match loc {
        None => e
        Some(loc) => tinterp_update_loc(loc, e)
      }
      tinterp_catching_error(call_trace, e => raise e, e)
    }
    e => raise e
  }
}

///|
/// [catch_error_loc loc tac]
fn[A] tinterp_catch_error_loc(
  loc : @lib.Loc?,
  tac : @engine.Tactic[A],
) -> @engine.Tactic[A] {
  match loc {
    None => tac
    Some(loc) =>
      @engine.tcl_orelse(tac, exn => {
        @engine.tcl_zero(tinterp_update_loc(loc, exn))
      })
  }
}

///|
/// [wrap_error tac k]
fn[A] tinterp_wrap_error(
  tac : @engine.Tactic[A],
  k : (Error) -> @engine.Tactic[A] raise,
) -> @engine.Tactic[A] {
  if tinterp_is_traced() {
    @engine.tcl_orelse(tac, k)
  } else {
    tac
  }
}

///|
/// [wrap_error_loc loc tac k]
fn[A] tinterp_wrap_error_loc(
  loc : @lib.Loc?,
  tac : @engine.Tactic[A],
  k : (Error) -> @engine.Tactic[A] raise,
) -> @engine.Tactic[A] {
  if tinterp_is_traced() {
    let k = match loc {
      None => k
      Some(loc) => (e : Error) => k(tinterp_update_loc(loc, e))
    }
    @engine.tcl_orelse(tac, k)
  } else {
    tinterp_catch_error_loc(loc, tac)
  }
}

///|
/// [catch_error_tac call_trace tac]
fn[A] tinterp_catch_error_tac(
  call_trace : LtacStack,
  tac : @engine.Tactic[A],
) -> @engine.Tactic[A] {
  tinterp_wrap_error(tac, e => {
    tinterp_catching_error(call_trace, e => @engine.tcl_zero(e), e)
  })
}

///|
/// [catch_error_tac_loc loc call_trace tac]
fn[A] tinterp_catch_error_tac_loc(
  loc : @lib.Loc?,
  call_trace : LtacStack,
  tac : @engine.Tactic[A],
) -> @engine.Tactic[A] {
  tinterp_wrap_error_loc(loc, tac, e => {
    tinterp_catching_error(call_trace, e => @engine.tcl_zero(e), e)
  })
}

///|
/// [curr_debug ist]
fn tinterp_curr_debug(ist : InterpSign) -> DebugInfo {
  match ist.extra.get(f_debug) {
    None => DebugOff
    Some(level) => level
  }
}

///|
/// [pr_closure env ist body]
fn tinterp_pr_closure(
  env : @kernel.Env,
  ist : @sorted_map.SortedMap[String, @pretyping.Val],
  body : GlobTacticExpr,
) -> @lib.Pp raise {
  let pp_body = pr_glob_tactic(env, body)
  let pr_sep = () => @lib.fnl()
  let pr_iarg = (b : (String, @pretyping.Val)) => {
    let (id, arg) = b
    let arg = tinterp_pr_argument_type(arg)
    @lib.hov(0, @lib.str(id) + @lib.spc() + @lib.str(":") + @lib.spc() + arg)
  }
  let pp_iargs = @lib.v(
    0,
    @lib.prlist_with_sep(
      pr_sep,
      pr_iarg,
      @list.List(@kernel.id_map_bindings(ist)),
    ),
  )
  pp_body + @lib.fnl() + @lib.str("in environment ") + @lib.fnl() + pp_iargs
}

///|
/// [pr_inspect env expr result]
fn tinterp_pr_inspect(
  env : @kernel.Env,
  expr : GlobTacticExpr,
  result : @pretyping.Val,
) -> @lib.Pp raise {
  let pp_expr = pr_glob_tactic(env, expr)
  let pp_result = match tinterp_to_tacvalue_val(result) {
    Some(VFun(_, _, _, ist, ul, b)) => {
      let body = if ul.is_empty() {
        b
      } else {
        @lib.CAst::make(TacFun((ul, b)))
      }
      @lib.str("a closure with body ") +
      @lib.fnl() +
      tinterp_pr_closure(env, ist, body)
    }
    Some(VRec(ist, body)) =>
      @lib.str("a recursive closure") +
      @lib.fnl() +
      tinterp_pr_closure(env, ist.val, body)
    None => {
      let pp_type = tinterp_pr_argument_type(result)
      @lib.str("an object of type") + @lib.spc() + pp_type
    }
  }
  pp_expr + @lib.fnl() + @lib.str("this is ") + pp_result
}

///|
/// [constr_of_id env id]: transforms an id into a constr if possible, or
/// fails with [Not_found].
fn tinterp_constr_of_id(env : @kernel.Env, id : String) -> @kernel.Constr raise {
  match env.lookup_named(id) {
    None => raise @library.NotFound
    Some(_) => @engine.mk_var(id)
  }
}

///|
/// [push_trace call ist]
fn tinterp_push_trace(
  call : (@lib.Loc?, LtacCallKind),
  ist : InterpSign,
) -> LtacTrace {
  if tinterp_is_traced() {
    match ist.extra.get(tinterp_f_trace) {
      None => (@list.List::singleton(call), @list.List::singleton(ist.lfun))
      Some((trace, varmaps)) => (trace.prepend(call), varmaps.prepend(ist.lfun))
    }
  } else {
    tinterp_empty_trace()
  }
}

///|
/// [propagate_trace ist loc id v]
fn tinterp_propagate_trace(
  ist : InterpSign,
  loc : @lib.Loc?,
  id : String,
  v : @pretyping.Val,
) -> @engine.Tactic[@pretyping.Val] {
  match tinterp_to_tacvalue_val(v) {
    None => @engine.tcl_unit(v)
    Some(tacv) =>
      match tacv {
        VFun(appl, _, _, lfun, it, b) => {
          let kn = match appl {
            GlbAppl(More((kn, _), tail=_)) => Some(kn)
            _ => None
          }
          let t = if it.is_empty() {
            b
          } else {
            @lib.CAst::make(TacFun((it, b)))
          }
          let trace = tinterp_push_trace((loc, LtacVarCall(kn, id, t)), ist)
          let ans = VFun(appl, trace, loc, lfun, it, b)
          @engine.tcl_unit(tinterp_of_tacvalue_val(ans))
        }
        VRec(_, _) => @engine.tcl_unit(v)
      }
  }
}

///|
/// [append_trace trace v]
fn tinterp_append_trace(
  _trace : LtacTrace,
  v : @pretyping.Val,
) -> @pretyping.Val {
  match tinterp_to_tacvalue_val(v) {
    Some(VFun(appl, trace_, loc, lfun, it, b)) =>
      tinterp_of_tacvalue_val(VFun(appl, trace_, loc, lfun, it, b))
    _ => v
  }
}

///|
/// [coerce_to_tactic loc id v]: dynamically check that an argument is a
/// tactic.
fn tinterp_coerce_to_tactic(
  loc : @lib.Loc?,
  id : String,
  v : @pretyping.Val,
) -> @pretyping.Val raise {
  match tinterp_to_tacvalue_val(v) {
    Some(VFun(appl, trace, _, lfun, it, b)) =>
      tinterp_of_tacvalue_val(VFun(appl, trace, loc, lfun, it, b))
    _ =>
      @lib.user_err(
        @lib.str("Variable ") +
        @lib.str(id) +
        @lib.str(" should be bound to a tactic."),
        loc?,
      )
  }
}

///|
/// [intro_pattern_of_ident id]
fn tinterp_intro_pattern_of_ident(id : String) -> IntroPattern {
  @lib.CAst::make(IntroNaming(IntroIdentifier(id)))
}

///|
/// [value_of_ident id]
fn tinterp_value_of_ident(id : String) -> @pretyping.Val {
  tinterp_in_gen(
    @pretyping.Genarg::topwit(wit_intropattern),
    tinterp_intro_pattern_of_ident(id),
  )
}

///|
/// [lfun1 +++ lfun2]: [Id.Map.fold Id.Map.add lfun1 lfun2].
fn tinterp_union_lfun(
  lfun1 : @sorted_map.SortedMap[String, @pretyping.Val],
  lfun2 : @sorted_map.SortedMap[String, @pretyping.Val],
) -> @sorted_map.SortedMap[String, @pretyping.Val] {
  let mut acc = lfun2
  for id, v in lfun1 {
    acc = acc.insert(id, v)
  }
  acc
}

///|
/// [extend_values_with_bindings (ln, lm) lfun]
fn tinterp_extend_values_with_bindings(
  subst : (@pretyping.BoundIdentMap, @pretyping.ExtendedPatvarMap),
  lfun : @sorted_map.SortedMap[String, @pretyping.Val],
) -> @sorted_map.SortedMap[String, @pretyping.Val] {
  let (ln, lm) = subst
  let of_cub = (c : @pretyping.ConstrUnderBinders) => {
    match c {
      (Empty, c) => Value::of_constr(c)
      _ => Value::of_constr_under_binders(c)
    }
  }
  // For compatibility, bound variables are visible only if no other binding
  // of the same name exists
  let mut accu : @sorted_map.SortedMap[String, @pretyping.Val] = @sorted_map.SortedMap::empty()
  for id, x in ln {
    accu = accu.insert(id, tinterp_value_of_ident(x))
  }
  accu = tinterp_union_lfun(lfun, accu)
  for id, c in lm {
    accu = accu.insert(id, of_cub(c))
  }
  accu
}

// Evaluation/interpretation -----------------------------------------------------

///|
/// [is_variable env id]
fn tinterp_is_variable(env : @kernel.Env, id : String) -> Bool {
  @engine.ids_of_named_context(env.named_context()).contains(id)
}

///|
/// [debugging_step ist pp]
fn tinterp_debugging_step(
  ist : InterpSign,
  pp : () -> @lib.Pp raise,
) -> @engine.NonLogical[Unit] {
  match tinterp_curr_debug(ist) {
    DebugOn(lev) =>
      defer_output(() => {
        let p = pp()
        @lib.str("Level ") + @lib.int(lev) + @lib.str(": ") + p + @lib.fnl()
      })
    _ => @engine.NonLogical::return_(())
  }
}

///|
/// [debugging_exception_step ist signal_anomaly e pp]
fn tinterp_debugging_exception_step(
  ist : InterpSign,
  signal_anomaly : Bool,
  e : Error,
  pp : () -> @lib.Pp raise,
) -> @engine.NonLogical[Unit] {
  let explain_exc = if signal_anomaly {
    explain_logic_error
  } else {
    explain_logic_error_no_anomaly
  }
  tinterp_debugging_step(ist, () => {
    let ex = explain_exc(e)
    pp() + @lib.spc() + @lib.str("raised the exception") + @lib.fnl() + ex
  })
}

///|
/// [ensure_freshness env]: we anonymize declarations which we know will not
/// be used. This assumes that the original context had no rels.
fn tinterp_ensure_freshness(env : @kernel.Env) -> @kernel.Env {
  @engine.process_rel_context(
    (d, e) => {
      let d : @kernel.RelDecl = match d {
        LocalAssum(na, t) => LocalAssum({ ..na, name: Anonymous, }, t)
        LocalDef(na, b, t) => LocalDef({ ..na, name: Anonymous, }, b, t)
      }
      @engine.push_rel(d, e)
    },
    env,
  )
}

///|
/// Whether an error is [Not_found] (possibly located).
fn tinterp_is_not_found(e : Error) -> Bool {
  @lib.Loc::strip(e) is @library.NotFound
}

///|
/// Whether an error is [CannotCoerceTo _] (possibly located).
fn tinterp_is_cannot_coerce(e : Error) -> Bool {
  @lib.Loc::strip(e) is CannotCoerceTo(_)
}

///|
/// [try_interp_ltac_var coerce ist env {loc; v = id}]: raises [Not_found]
/// if not in interpretation sign.
fn[A] tinterp_try_interp_ltac_var(
  coerce : (@pretyping.Val) -> A raise,
  ist : InterpSign,
  env : (@kernel.Env, @engine.EvarMap)?,
  locid : @lib.CAst[String],
) -> A raise {
  let id = locid.v
  let v = match ist.lfun.get(id) {
    Some(v) => v
    None => raise @library.NotFound
  }
  coerce(v) catch {
    e =>
      match @lib.Loc::strip(e) {
        CannotCoerceTo(s) => error_ltac_variable(loc?=locid.loc, id, env, v, s)
        _ => raise e
      }
  }
}

///|
/// [interp_ltac_var coerce ist env locid]
pub fn[A] interp_ltac_var(
  coerce : (@pretyping.Val) -> A raise,
  ist : InterpSign,
  env : (@kernel.Env, @engine.EvarMap)?,
  id : @lib.CAst[String],
) -> A raise {
  tinterp_try_interp_ltac_var(coerce, ist, env, id) catch {
    e if tinterp_is_not_found(e) =>
      @lib.anomaly(
        @lib.str("Detected '") +
        @lib.str(id.v) +
        @lib.str("' as ltac var at interning time."),
      )
    e => raise e
  }
}

///|
/// [interp_ident ist env sigma id]
pub fn interp_ident(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
) -> String raise {
  tinterp_try_interp_ltac_var(
    v => coerce_var_to_ident(false, env, sigma, v),
    ist,
    Some((env, sigma)),
    @lib.CAst::make(id),
  ) catch {
    e if tinterp_is_not_found(e) => id
    e => raise e
  }
}

///|
/// [interp_name ist env sigma na]: interprets an optional identifier, bound
/// or fresh.
fn tinterp_interp_name(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  na : @kernel.Name,
) -> @kernel.Name raise {
  match na {
    Anonymous => Anonymous
    Name(id) => Name(interp_ident(ist, env, sigma, id))
  }
}

///|
/// [interp_intro_pattern_var loc ist env sigma id]
fn tinterp_interp_intro_pattern_var(
  loc : @lib.Loc?,
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
) -> @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr] raise {
  tinterp_try_interp_ltac_var(
    v => coerce_to_intro_pattern(sigma, v),
    ist,
    Some((env, sigma)),
    @lib.CAst::make(id, loc?),
  ) catch {
    e if tinterp_is_not_found(e) => IntroNaming(IntroIdentifier(id))
    e => raise e
  }
}

///|
/// [interp_intro_pattern_naming_var loc ist env sigma id]
fn tinterp_interp_intro_pattern_naming_var(
  loc : @lib.Loc?,
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
) -> @engine.IntroPatternNamingExpr raise {
  tinterp_try_interp_ltac_var(
    v => coerce_to_intro_pattern_naming(sigma, v),
    ist,
    Some((env, sigma)),
    @lib.CAst::make(id, loc?),
  ) catch {
    e if tinterp_is_not_found(e) => IntroIdentifier(id)
    e => raise e
  }
}

///|
/// [interp_int ist ({loc; v = id} as locid)]
pub fn interp_int(ist : InterpSign, id : @lib.CAst[String]) -> Int32 raise {
  tinterp_try_interp_ltac_var(v => coerce_to_int(v), ist, None, id) catch {
    e if tinterp_is_not_found(e) =>
      @lib.user_err(
        @lib.str("Unbound variable ") + @lib.str(id.v) + @lib.str("."),
        loc?=id.loc,
      )
    e => raise e
  }
}

///|
/// [interp_int_or_var ist v]
pub fn interp_int_or_var(
  ist : InterpSign,
  v : @pretyping.OrVar[Int32],
) -> Int32 raise {
  match v {
    ArgVar(locid) => interp_int(ist, locid)
    ArgArg(n) => n
  }
}

///|
/// [interp_nat_or_var ist x]
fn tinterp_interp_nat_or_var(
  ist : InterpSign,
  x : @pretyping.OrVar[Int32],
) -> Int32 raise {
  let loc = match x {
    ArgVar(v) => v.loc
    ArgArg(_) => None
  }
  let x = interp_int_or_var(ist, x)
  if x < 0 {
    @lib.user_err(@lib.str("Nonnegative number expected."), loc?)
  } else {
    x
  }
}

///|
/// [interp_int_as_list ist v]
fn tinterp_interp_int_as_list(
  ist : InterpSign,
  v : @pretyping.OrVar[Int32],
) -> @list.List[Int32] raise {
  match v {
    ArgVar(locid) =>
      try {
        match ist.lfun.get(locid.v) {
          None => raise @library.NotFound
          Some(x) => coerce_to_int_list(x)
        }
      } catch {
        e if tinterp_is_not_found(e) || tinterp_is_cannot_coerce(e) =>
          @list.List::singleton(interp_int(ist, locid))
        e => raise e
      }
    ArgArg(n) => @list.List::singleton(n)
  }
}

///|
/// [interp_int_list ist l]
fn tinterp_interp_int_list(
  ist : InterpSign,
  l : @list.List[@pretyping.OrVar[Int32]],
) -> @list.List[Int32] raise {
  l.map(x => tinterp_interp_int_as_list(ist, x)).flatten()
}

///|
/// [interp_hyp ist env sigma ({loc; v = id} as locid)]: interprets a bound
/// variable (especially an existing hypothesis).
pub fn interp_hyp(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : @lib.CAst[String],
) -> String raise {
  // Look first in lfun for a value coercible to a variable
  tinterp_try_interp_ltac_var(
    v => coerce_to_hyp(env, sigma, v),
    ist,
    Some((env, sigma)),
    id,
  ) catch {
    e if tinterp_is_not_found(e) =>
      // Then look if bound in the proof context at calling time
      if tinterp_is_variable(env, id.v) {
        id.v
      } else {
        @lib.Loc::raise_with_loc(
          @proofs.RefinerError(env, sigma, NoSuchHyp(id.v)),
          loc?=id.loc,
        )
      }
    e => raise e
  }
}

///|
/// [interp_hyp_list_as_list ist env sigma ({loc; v = id} as x)]
fn tinterp_interp_hyp_list_as_list(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @lib.CAst[String],
) -> @list.List[String] raise {
  try {
    match ist.lfun.get(x.v) {
      None => raise @library.NotFound
      Some(v) => coerce_to_hyp_list(env, sigma, v)
    }
  } catch {
    e if tinterp_is_not_found(e) || tinterp_is_cannot_coerce(e) =>
      @list.List::singleton(interp_hyp(ist, env, sigma, x))
    e => raise e
  }
}

///|
/// [interp_hyp_list ist env sigma l]
fn tinterp_interp_hyp_list(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@lib.CAst[String]],
) -> @list.List[String] raise {
  l.map(x => tinterp_interp_hyp_list_as_list(ist, env, sigma, x)).flatten()
}

///|
/// [interp_genarg_var_list ist lc]
fn tinterp_interp_genarg_var_list(
  ist : InterpSign,
  lc : @list.List[@lib.CAst[String]],
) -> Ftactic[@list.List[String]] {
  ftactic_enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let lc = tinterp_interp_hyp_list(ist, env, sigma, lc)
    ftactic_return(lc)
  })
}

///|
/// [interp_reference ist env sigma r]
fn tinterp_interp_reference(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)],
) -> @kernel.GlobRef raise {
  match r {
    ArgArg((_, r)) => r
    ArgVar({ loc, v: id, }) =>
      tinterp_try_interp_ltac_var(
        v => coerce_to_reference(sigma, v),
        ist,
        Some((env, sigma)),
        @lib.CAst::make(id, loc?),
      ) catch {
        e if tinterp_is_not_found(e) =>
          match env.lookup_named(id) {
            Some(d) => VarRef(d.id())
            None =>
              @library.Nametab::error_global_not_found(
                @library.qualid_of_ident(id, loc?),
              )
          }
        e => raise e
      }
  }
}

///|
/// [try_interp_evaluable env (loc, id)]: raises [Not_found] if [id] is not
/// a declared variable.
fn tinterp_try_interp_evaluable(
  env : @kernel.Env,
  id : String,
) -> @pretyping.EvaluableRef raise {
  match env.lookup_named(id) {
    None => raise @library.NotFound
    Some(NLocalDef(_, _, _, _)) => EvalVarRef(id)
    Some(_) => @pretyping.error_not_evaluable(VarRef(id))
  }
}

///|
/// [interp_evaluable ist env sigma r]
fn tinterp_interp_evaluable(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : GCst,
) -> @pretyping.EvaluableRef raise {
  match r {
    ArgArg((r, Some({ loc, v: id, }))) =>
      // Maybe [id] has been introduced by Intro-like tactics
      tinterp_try_interp_evaluable(env, id) catch {
        e if tinterp_is_not_found(e) =>
          match r {
            EvalConstRef(_) => r
            EvalProjectionRef(_) => r
            _ =>
              @library.Nametab::error_global_not_found(
                @library.qualid_of_ident(id, loc?),
              )
          }
        e => raise e
      }
    ArgArg((r, None)) => r
    ArgVar({ loc, v: id, }) =>
      tinterp_try_interp_ltac_var(
        v => coerce_to_evaluable_ref(env, sigma, v),
        ist,
        Some((env, sigma)),
        @lib.CAst::make(id, loc?),
      ) catch {
        e if tinterp_is_not_found(e) =>
          tinterp_try_interp_evaluable(env, id) catch {
            e if tinterp_is_not_found(e) =>
              @library.Nametab::error_global_not_found(
                @library.qualid_of_ident(id, loc?),
              )
            e => raise e
          }
        e => raise e
      }
  }
}

///|
/// [interp_occurrences ist occs]
fn tinterp_interp_occurrences(
  ist : InterpSign,
  occs : @pretyping.OccurrencesGen[@pretyping.OrVar[Int32]],
) -> @pretyping.OccurrencesGen[Int32] raise {
  @pretyping.occurrences_map(l => tinterp_interp_int_list(ist, l), occs)
}

///|
/// [interp_occurrences_expr ist occs]
fn tinterp_interp_occurrences_expr(
  ist : InterpSign,
  occs : @pretyping.OccurrencesGen[@pretyping.OrVar[Int32]],
) -> @pretyping.OccurrencesGen[@pretyping.OrVar[Int32]] raise {
  // XXX we should be able to delete this function but hyp clauses still use
  // occurrences_expr
  let occs = tinterp_interp_occurrences(ist, occs)
  @pretyping.occurrences_map(
    l => l.map(x => (ArgArg(x) : @pretyping.OrVar[Int32])),
    occs,
  )
}

///|
/// [interp_hyp_location ist env sigma ((occs, id), hl)]
fn tinterp_interp_hyp_location(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : (
    (@pretyping.OccurrencesGen[@pretyping.OrVar[Int32]], @lib.CAst[String]),
    @pretyping.HypLocationFlag,
  ),
) -> (
  (@pretyping.OccurrencesGen[@pretyping.OrVar[Int32]], String),
  @pretyping.HypLocationFlag,
) raise {
  let ((occs, id), hl) = x
  // OCaml evaluates the components of the pair right to left
  let id = interp_hyp(ist, env, sigma, id)
  let occs = tinterp_interp_occurrences_expr(ist, occs)
  ((occs, id), hl)
}

///|
/// [interp_hyp_location_list_as_list ist env sigma x]
fn tinterp_interp_hyp_location_list_as_list(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : (
    (@pretyping.OccurrencesGen[@pretyping.OrVar[Int32]], @lib.CAst[String]),
    @pretyping.HypLocationFlag,
  ),
) -> @list.List[
  (
    (@pretyping.OccurrencesGen[@pretyping.OrVar[Int32]], String),
    @pretyping.HypLocationFlag,
  ),
] raise {
  let ((occs, id), hl) = x
  match (occs, hl) {
    (AllOccurrences, InHyp) =>
      tinterp_interp_hyp_list_as_list(ist, env, sigma, id).map(id => {
        ((AllOccurrences, id), InHyp)
      })
    _ => @list.List::singleton(tinterp_interp_hyp_location(ist, env, sigma, x))
  }
}

///|
/// [interp_clause ist env sigma { onhyps = ol; concl_occs = occs }]
fn tinterp_interp_clause(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cl : @pretyping.ClauseExpr[@lib.CAst[String]],
) -> @pretyping.Clause raise {
  // OCaml evaluates the fields of the record right to left
  let concl_occs = tinterp_interp_occurrences_expr(ist, cl.concl_occs)
  let onhyps = match cl.onhyps {
    None => None
    Some(l) =>
      Some(
        l
        .map(x => tinterp_interp_hyp_location_list_as_list(ist, env, sigma, x))
        .flatten(),
      )
  }
  { onhyps, concl_occs, }
}
