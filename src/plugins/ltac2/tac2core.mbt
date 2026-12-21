// Port of plugins/ltac2/tac2core.ml: the Ltac2 primitives (externals), the
// error machinery of Ltac2 ([throw_], [pf_apply], [wrap_exceptions]), the
// pretyping flags of Ltac2 terms and the finite sets and maps of Ltac2
// (tac2core_part2.mbt: terms, patterns; tac2core_part3.mbt: errors, control,
// environment, inductives, modules; tac2core_part4.mbt: sets and maps).
//
// Deviations:
// * [throw] is a keyword of MoonBit: [Tac2core.throw] is [throw_].
// * The [let () = define ...] blocks are the functions [init_tac2core_1]
//   (printing to [Pstring]), [init_tac2core_2] (terms, primitive integers,
//   equalities, patterns), [init_tac2core_3] (errors, control, fresh
//   names, environment, inductives, schemes, projections, modules), then
//   come the module-level lets of the maps ([t2core_map_tag_ext],
//   [t2core_set_ext], [t2core_map_ext], then [ident_map_tag],
//   [int_map_tag], [string_map_tag], [inductive_map_tag],
//   [constructor_map_tag], [constant_map_tag], each of which defines its
//   tag external) and [init_tac2core_4] (the [fset_*] / [fmap_*]
//   externals); init_order.mbt runs them in this order.
// * [Exninfo]: the [fatal_flag] field is [ExnInfo.fatal] (tac2bt.mbt);
//   [Proofview.NonLogical.raise (e, info)] records the info of [e] when it
//   runs ([t2core_lift_raise]); [Proofview.tclZERO ~info] is
//   [tcl_zero_info]. [message_of_exninfo] prints the extra information of
//   an info by recording it for a fresh carrier error
//   ([T2coreExninfoCarrier]) given to [CErrors::print_extra], whose
//   handlers read the info of the error they are given.
// * The OCaml [int] operations are on 32-bit [Int]s (as in the rest of the
//   port): [int_lsr] is the logical shift of the 32-bit word; [int_div] and
//   [int_mod] by [-1] are computed without trapping ([min_int / -1] wraps
//   as in OCaml).
// * Ltac2 strings are [FixedArray[Byte]]: the [string_*] externals check
//   the bounds where OCaml's [Bytes] functions raise [Invalid_argument];
//   [pstring_to_string] / [pstring_of_string] use the [bytes]
//   representation (the same [ValStr] values as OCaml's [string] one,
//   without the UTF-8 conversion of [Tac2ffi.string], since primitive
//   strings are arbitrary bytes).
// * [ident_of_string] tests the validity of the identifier
//   ([Unicode.ident_refutation], what [Id.of_string] checks) instead of
//   catching the [UserError] of [Id.of_string].
// * [Nametab.Modules.pr] / [ModTypes.pr] / [OpenMods.pr] are [pr_qualid] of
//   the shortest qualid of the module (what [EasyNoWarn]'s [pr] computes);
//   [ModPath.subpath] is [t2core_subpath].
// * The first-class modules of the finite maps (tac2core_part4.mbt): the
//   module type [MapType] is the record of operations [MapType[A, S, M]]
//   ([S.t] = [S], [valexpr M.t] = [M], [repr] = [repr]); the
//   [('a,'set,'map) map_tag] [MapTagDyn] tag is [MapTag[A, S, M]];
//   [map_tag_eq] answers a [Bool] (no type-equality witness); the
//   existentials [any_map_tag], [tagged_set], [tagged_map] are
//   [AnyMapTag] (the operations of [get_map tag] on erased values),
//   [TaggedSet] and [TaggedMap] (the tag and the [Dyn] of the set / map),
//   built by [any_map_tag], [tagged_set], [tagged_map]. [map_repr] is
//   [core_map_repr] (Tac2ffi exports [map_repr]). The keys of
//   [string_map_tag] ([String.Set] / [String.Map]) are the [Bytes] of the
//   Ltac2 strings (not the lossy UTF-8 decoding of [Tac2ffi.string]),
//   listed in the order of OCaml's [String.compare].

///|
/// [ltac2_plugin]
let t2core_ltac2_plugin : String = "rocq-runtime.plugins.ltac2"

///|
/// [constr_flags]
pub let constr_flags : @pretyping.InferenceFlags = {
  use_coercions: true,
  use_typeclasses: UseTC,
  solve_unification_constraints: true,
  fail_evar: true,
  expand_evars: true,
  program_mode: false,
  poly: @engine.PolyFlags::default(),
  undeclared_evars_rr: false,
  unconstrained_sorts: false,
}

///|
/// [open_constr_no_classes_flags]
pub let open_constr_no_classes_flags : @pretyping.InferenceFlags = {
  use_coercions: true,
  use_typeclasses: NoUseTC,
  solve_unification_constraints: true,
  fail_evar: false,
  expand_evars: false,
  program_mode: false,
  poly: @engine.PolyFlags::default(),
  undeclared_evars_rr: false,
  unconstrained_sorts: false,
}

///|
/// [preterm_flags]
pub let preterm_flags : @pretyping.InferenceFlags = {
  use_coercions: true,
  use_typeclasses: NoUseTC,
  solve_unification_constraints: true,
  fail_evar: false,
  expand_evars: false,
  program_mode: false,
  poly: @engine.PolyFlags::default(),
  undeclared_evars_rr: false,
  unconstrained_sorts: false,
}

// Standard values -------------------------------------------------------------

///|
/// [v_blk]
fn t2core_v_blk(tag : Int32, v : Array[Valexpr]) -> Valexpr {
  Valexpr::make_block(tag, v)
}

///|
/// [of_relevance]
fn t2core_of_relevance(r : @kernel.Relevance) -> Valexpr {
  match r {
    Relevant => ValInt(0)
    Irrelevant => ValInt(1)
    RelevanceVar(q) => ValBlk(0, [of_qvar(q)])
  }
}

///|
/// [to_relevance]
fn t2core_to_relevance(v : Valexpr) -> @kernel.Relevance {
  match v {
    ValInt(0) => Relevant
    ValInt(1) => Irrelevant
    ValBlk(0, [qvar]) => {
      let qvar = to_qvar(qvar)
      RelevanceVar(qvar)
    }
    _ => abort("Tac2core.to_relevance: assertion failed")
  }
}

///|
/// [relevance] (XXX upstream: ltac2 exposes relevance internals so breaks
/// the ERelevance abstraction)
let t2core_relevance : FfiRepr[@kernel.Relevance] = make_repr(
  t2core_of_relevance, t2core_to_relevance,
)

///|
/// [of_rec_declaration]
fn t2core_of_rec_declaration(def : @kernel.RecDecl) -> (Valexpr, Valexpr) {
  let binders = def.names.mapi((i, na) => (na, def.types[i]))
  (of_array(of_binder, binders), of_array(of_constr, def.bodies))
}

///|
/// [to_rec_declaration]
fn t2core_to_rec_declaration(nas : Valexpr, cs : Valexpr) -> @kernel.RecDecl {
  let nas = to_array(to_binder, nas)
  {
    names: nas.map(p => p.0),
    types: nas.map(p => p.1),
    bodies: to_array(to_constr, cs),
  }
}

///|
/// [of_case_invert]
fn t2core_of_case_invert(iv : @kernel.CaseInvert) -> Valexpr {
  match iv {
    NoInvert => ValInt(0)
    CaseInvert(indices) => t2core_v_blk(0, [of_array(of_constr, indices)])
  }
}

///|
/// [to_case_invert]
fn t2core_to_case_invert(v : Valexpr) -> @kernel.CaseInvert {
  match v {
    ValInt(0) => NoInvert
    ValBlk(0, [indices]) => {
      let indices = to_array(to_constr, indices)
      CaseInvert(indices)
    }
    _ => abort("Anomaly: unexpected value shape")
  }
}

///|
/// [of_result f] ([Inl c] is [Ok(c)], [Inr e] is [Err(e)])
fn[A] t2core_of_result(f : (A) -> Valexpr, r : Result[A, IExn]) -> Valexpr {
  match r {
    Ok(c) => t2core_v_blk(0, [f(c)])
    Err(e) => t2core_v_blk(1, [of_exn(e)])
  }
}

// Helper functions ------------------------------------------------------------

///|
/// [thaw f]
fn[A] t2core_thaw(
  f : (Unit) -> @engine.Tactic[A] raise,
) -> @engine.Tactic[A] raise {
  f(())
}

///|
/// [has_fatal_flag info]
fn t2core_has_fatal_flag(info : ExnInfo) -> Bool {
  info.fatal
}

///|
/// [set_bt info]
fn t2core_set_bt(info : ExnInfo) -> @engine.Tactic[ExnInfo] {
  if print_ltac2_backtrace.val {
    @engine.tcl_bind(get_backtrace(), bt => {
      @engine.tcl_unit(info.add_backtrace(bt))
    })
  } else {
    @engine.tcl_unit(info)
  }
}

///|
/// [Proofview.tclLIFT (Proofview.NonLogical.raise (e, info))]
fn[A] t2core_lift_raise(e : Error, info : ExnInfo) -> @engine.Tactic[A] {
  @engine.tcl_lift(
    @engine.NonLogical::bind(
      @engine.NonLogical::make(() => exninfo_record(e, info)),
      _ => @engine.NonLogical::raise_(e),
    ),
  )
}

///|
/// [throw ?info e]: raises [e] as a fatal error (not caught by the
/// backtracking of the tactic monad).
pub fn[A] throw_(
  info~ : ExnInfo = exninfo_null,
  e : Error,
) -> @engine.Tactic[A] {
  @engine.tcl_bind(t2core_set_bt(info), info => {
    let info = { ..info, fatal: true, }
    t2core_lift_raise(e, info)
  })
}

///|
/// [fail ?info e]
fn[A] t2core_fail(
  info~ : ExnInfo = exninfo_null,
  e : Error,
) -> @engine.Tactic[A] {
  @engine.tcl_bind(t2core_set_bt(info), info => tcl_zero_info(e, info))
}

///|
/// [return x]
fn[A] t2core_return(x : A) -> @engine.Tactic[A] {
  @engine.tcl_unit(x)
}

///|
/// [pname ?plugin s]
fn t2core_pname(
  plugin~ : String = t2core_ltac2_plugin,
  s : String,
) -> MlTacticName {
  { mltac_plugin: plugin, mltac_tactic: s, }
}

///|
/// [catchable_exception]
fn t2core_catchable_exception(e : Error) -> Bool {
  match @lib.Loc::strip(e) {
    @engine.Exception(_) => false
    _ => @lib.CErrors::noncritical(e)
  }
}

///|
/// [wrap_exceptions ?passthrough f]: adds the Ltac2 backtrace. With
/// [passthrough=false] (default), acts like [Proofview.wrap_exceptions] +
/// Ltac2 backtrace handling.
pub fn[A] wrap_exceptions(
  passthrough~ : Bool = false,
  f : () -> @engine.Tactic[A] raise,
) -> @engine.Tactic[A] {
  f() catch {
    e => {
      let (e, info) = exninfo_capture(e)
      @engine.tcl_bind(t2core_set_bt(info), info => {
        if !passthrough && t2core_catchable_exception(e) {
          if t2core_has_fatal_flag(info) {
            t2core_lift_raise(e, info)
          } else {
            tcl_zero_info(e, info)
          }
        } else {
          exninfo_iraise((e, info))
        }
      })
    }
  }
}

///|
/// [assert_focussed]
fn t2core_assert_focussed() -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.Goal::goals(), gls => {
    match gls {
      More(_, tail=Empty) => @engine.tcl_unit(())
      Empty | More(_, tail=More(_)) => throw_(err_notfocussed)
    }
  })
}

///|
/// [pf_apply ?catch_exceptions f]: runs [f] in the environment and evar map
/// of the focused goal (or the global ones when there is no goal); fatal
/// error [Not_focussed] when there are several goals. [catch_exceptions]
/// (default false): whether the errors raised by [f] become failures of the
/// tactic.
pub fn[A] pf_apply(
  catch_exceptions~ : Bool = false,
  f : (@kernel.Env, @engine.EvarMap) -> @engine.Tactic[A] raise,
) -> @engine.Tactic[A] {
  let f = (env, sigma) => {
    wrap_exceptions(passthrough=!catch_exceptions, () => f(env, sigma))
  }
  @engine.tcl_bind(@engine.Goal::goals(), gls => {
    match gls {
      Empty =>
        @engine.tcl_bind(@engine.tcl_env(), env => {
          @engine.tcl_bind(@engine.tcl_evarmap(), sigma => f(env, sigma))
        })
      More(gl, tail=Empty) =>
        @engine.tcl_bind(gl, gl => f(gl.env(), gl.sigma()))
      More(_, tail=More(_)) => throw_(err_notfocussed)
    }
  })
}

///|
/// [define ?plugin s spec f] (Tac2externals' [define] of [pname ?plugin s])
fn[F] t2core_define(
  plugin~ : String = t2core_ltac2_plugin,
  s : String,
  spec : Spec[F],
  f : F,
) -> Unit {
  define_(t2core_pname(plugin~, s), spec, f)
}

///|
/// A fresh error carrying an info, for [message_of_exninfo].
priv suberror T2coreExninfoCarrier {
  T2coreExninfoCarrier(Ref[Unit])
}

///|
/// [CErrors.print_extra info]
fn t2core_print_extra(info : ExnInfo) -> @lib.Pp {
  let e = T2coreExninfoCarrier(Ref(()))
  exninfo_record(e, info)
  @lib.CErrors::print_extra(e)
}

// Byte strings ----------------------------------------------------------------

///|
fn t2core_bytes_of_ltac2(s : FixedArray[Byte]) -> Bytes {
  Bytes::makei(s.length(), i => s[i])
}

///|
fn t2core_ltac2_of_bytes(b : Bytes) -> FixedArray[Byte] {
  b.to_fixedarray()
}

///|
/// [Bytes.compare]
fn t2core_bytes_compare(a : FixedArray[Byte], b : FixedArray[Byte]) -> Int32 {
  let la = a.length()
  let lb = b.length()
  let n = if la < lb { la } else { lb }
  for i in 0..<n {
    if a[i] != b[i] {
      return if a[i] < b[i] { -1 } else { 1 }
    }
  }
  if la < lb {
    -1
  } else if la > lb {
    1
  } else {
    0
  }
}

///|
/// [Bytes.equal]
fn t2core_bytes_equal(a : FixedArray[Byte], b : FixedArray[Byte]) -> Bool {
  t2core_bytes_compare(a, b) == 0
}

///|
/// [Bytes.concat sep l]
fn t2core_bytes_concat(
  sep : FixedArray[Byte],
  l : @list.List[FixedArray[Byte]],
) -> FixedArray[Byte] {
  let buf : Array[Byte] = []
  let mut first = true
  for s in l {
    if !first {
      for b in sep {
        buf.push(b)
      }
    }
    first = false
    for b in s {
      buf.push(b)
    }
  }
  FixedArray::from_array(buf)
}

// Printing --------------------------------------------------------------------

///|
/// [arity_of_format fmt]
fn t2core_arity_of_format(fmt : @list.List[Format]) -> Int32 {
  fmt.fold(init=0, (accu, f) => {
    match f {
      FmtLiteral(_) => accu
      FmtString | FmtInt | FmtConstr | FmtIdent | FmtMessage => 1 + accu
      FmtAlpha | FmtAlpha0 => 2 + accu
    }
  })
}

///|
fn t2core_pop1(l : @list.List[Valexpr]) -> (Valexpr, @list.List[Valexpr]) {
  match l {
    Empty => abort("Tac2core.format_kfprintf: assertion failed")
    More(x, tail=l) => (x, l)
  }
}

///|
fn t2core_pop2(
  l : @list.List[Valexpr],
) -> (Valexpr, Valexpr, @list.List[Valexpr]) {
  match l {
    Empty | More(_, tail=Empty) =>
      abort("Tac2core.format_kfprintf: assertion failed")
    More(x, tail=More(y, tail=l)) => (x, y, l)
  }
}

///|
/// The [eval] of [format_kfprintf].
fn t2core_kfprintf_eval(
  k : Closure,
  accu : @lib.Pp,
  args : @list.List[Valexpr],
  fmt : @list.List[Format],
) -> @engine.Tactic[Valexpr] raise {
  match fmt {
    Empty => apply(k, @list.List([of_pp(accu)]))
    More(tag, tail=fmt) =>
      match tag {
        FmtLiteral(s) => t2core_kfprintf_eval(k, accu + @lib.str(s), args, fmt)
        FmtString => {
          let (s, args) = t2core_pop1(args)
          let pp = @lib.str(to_string(s))
          t2core_kfprintf_eval(k, accu + pp, args, fmt)
        }
        FmtInt => {
          let (i, args) = t2core_pop1(args)
          let pp = @lib.int(to_int(i))
          t2core_kfprintf_eval(k, accu + pp, args, fmt)
        }
        FmtConstr => {
          let (c, args) = t2core_pop1(args)
          let c = to_constr(c)
          pf_apply((env, sigma) => {
            let pp = @printing.pr_econstr_env(env, sigma, c)
            t2core_kfprintf_eval(k, accu + pp, args, fmt)
          })
        }
        FmtIdent => {
          let (i, args) = t2core_pop1(args)
          let pp = @lib.str(to_ident(i))
          t2core_kfprintf_eval(k, accu + pp, args, fmt)
        }
        FmtMessage => {
          let (m, args) = t2core_pop1(args)
          let m = to_pp(m)
          t2core_kfprintf_eval(k, accu + m, args, fmt)
        }
        FmtAlpha => {
          let (f, x, args) = t2core_pop2(args)
          @engine.tcl_bind(apply_val(f, @list.List([of_unit(()), x])), pp => {
            t2core_kfprintf_eval(k, accu + to_pp(pp), args, fmt)
          })
        }
        FmtAlpha0 => {
          let (f, x, args) = t2core_pop2(args)
          @engine.tcl_bind(apply_val(f, @list.List([x])), pp => {
            t2core_kfprintf_eval(k, accu + to_pp(pp), args, fmt)
          })
        }
      }
  }
}

///|
/// [Array.blit] / [Array.fill] / [Bytes.sub] bounds: [Invalid_argument]
/// unless [0 <= off], [0 <= len] and [off + len <= length].
fn t2core_valid_range(off : Int32, len : Int32, length : Int32) -> Bool {
  off >= 0 && len >= 0 && off <= length - len
}

///|
/// Printing, formats, arrays, identifiers, integers, characters, strings
/// and primitive strings.
fn init_tac2core_1() -> Unit {
  // Printing
  t2core_define("print", arrow(pp, ret(unit)), pp => {
    @lib.Feedback::msg_notice(pp)
  })
  t2core_define("message_empty", ret(pp), @lib.mt())
  t2core_define("message_of_int", arrow(int, ret(pp)), n => @lib.int(n))
  t2core_define("message_of_string", arrow(string, ret(pp)), s => @lib.str(s))
  t2core_define("message_to_string", arrow(pp, ret(string)), pp => {
    @lib.string_of_ppcmds(pp)
  })
  t2core_define("message_of_constr", arrow(constr, tac(pp)), c => {
    pf_apply((env, sigma) => {
      t2core_return(@printing.pr_econstr_env(env, sigma, c))
    })
  })
  t2core_define("message_of_lconstr", arrow(constr, tac(pp)), c => {
    pf_apply((env, sigma) => {
      t2core_return(@printing.pr_leconstr_env(env, sigma, c))
    })
  })
  t2core_define("message_of_preterm", arrow(preterm, tac(pp)), c => {
    pf_apply((env, sigma) => {
      t2core_return(@printing.pr_closed_glob_env(env, sigma, c))
    })
  })
  t2core_define("message_of_lpreterm", arrow(preterm, tac(pp)), c => {
    pf_apply((env, sigma) => {
      t2core_return(@printing.pr_closed_lglob_env(env, sigma, c))
    })
  })
  t2core_define("message_of_ident", arrow(ident, ret(pp)), id => @lib.str(id))
  t2core_define("constant_print", arrow(constant, ret(pp)), c => {
    @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), ConstRef(c))
  })
  t2core_define("projection_print", arrow(projection, ret(pp)), p => {
    @library.Nametab::pr_global_env(
      @sorted_set.SortedSet::empty(),
      ConstRef(@library.Global::env().projection_repr_constant(p.repr)),
    )
  })
  t2core_define("ind_print", arrow(inductive, ret(pp)), ind => {
    @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), IndRef(ind))
  })
  t2core_define("constructor_print", arrow(constructor_, ret(pp)), ctor => {
    @library.Nametab::pr_global_env(
      @sorted_set.SortedSet::empty(),
      ConstructRef(ctor),
    )
  })
  t2core_define("message_of_exn", arrow(valexpr, eret(pp)), v => {
    (env, sigma) => {
      pr_valexpr(
        env,
        sigma,
        v,
        (GTypRef(Other(refs_t_exn), @list.List([])) : GlbTypexpr[Int32]),
      )
    }
  })
  t2core_define("message_concat", arrow(pp, arrow(pp, ret(pp))), a => b => a + b)
  t2core_define("message_force_new_line", ret(pp), @lib.fnl())
  t2core_define("message_break", arrow(int, arrow(int, ret(pp))), i => {
    j => @lib.brk(i, j)
  })
  t2core_define("message_space", ret(pp), @lib.spc())
  t2core_define("message_hbox", arrow(pp, ret(pp)), pp => @lib.h(pp))
  t2core_define("message_vbox", arrow(int, arrow(pp, ret(pp))), n => {
    pp => @lib.v(n, pp)
  })
  t2core_define("message_hvbox", arrow(int, arrow(pp, ret(pp))), n => {
    pp => @lib.hv(n, pp)
  })
  t2core_define("message_hovbox", arrow(int, arrow(pp, ret(pp))), n => {
    pp => @lib.hov(n, pp)
  })
  t2core_define("format_stop", ret(format), @list.List([]))
  t2core_define("format_string", arrow(format, ret(format)), s => {
    s.prepend(FmtString)
  })
  t2core_define("format_int", arrow(format, ret(format)), s => s.prepend(FmtInt))
  t2core_define("format_constr", arrow(format, ret(format)), s => {
    s.prepend(FmtConstr)
  })
  t2core_define("format_ident", arrow(format, ret(format)), s => {
    s.prepend(FmtIdent)
  })
  t2core_define("format_literal", arrow(string, arrow(format, ret(format))), lit => {
    s => s.prepend(FmtLiteral(lit))
  })
  t2core_define("format_alpha", arrow(format, ret(format)), s => {
    s.prepend(FmtAlpha)
  })
  t2core_define("format_alpha0", arrow(format, ret(format)), s => {
    s.prepend(FmtAlpha0)
  })
  t2core_define("format_message", arrow(format, ret(format)), s => {
    s.prepend(FmtMessage)
  })
  t2core_define(
    "format_kfprintf",
    arrow(closure, arrow(format, tac(valexpr))),
    k => {
      fmt => {
        let arity = t2core_arity_of_format(fmt)
        let eval = (v : @list.List[Valexpr]) => {
          t2core_kfprintf_eval(k, @lib.mt(), v, fmt)
        }
        if arity == 0 {
          eval(@list.List([]))
        } else {
          t2core_return(of_closure(abstract_(arity, eval)))
        }
      }
    },
  )
  t2core_define(
    "format_ikfprintf",
    arrow(closure, arrow(valexpr, arrow(format, tac(valexpr)))),
    k => {
      v => {
        fmt => {
          let arity = t2core_arity_of_format(fmt)
          let eval = (_args : @list.List[Valexpr]) => apply(k, @list.List([v]))
          if arity == 0 {
            eval(@list.List([]))
          } else {
            t2core_return(of_closure(abstract_(arity, eval)))
          }
        }
      }
    },
  )
  // Array
  t2core_define("array_empty", ret(valexpr), t2core_v_blk(0, []))
  t2core_define("array_make", arrow(int, arrow(valexpr, tac(valexpr))), n => {
    x => {
      if n < 0 {
        throw_(err_outofbounds)
      } else {
        t2core_return(t2core_v_blk(0, Array::make(n, x)))
      }
    }
  })
  t2core_define("array_length", arrow(block, ret(int)), b => b.1.length())
  t2core_define(
    "array_set",
    arrow(block, arrow(int, arrow(valexpr, tac(unit)))),
    b => {
      n => {
        x => {
          let v = b.1
          if n < 0 || n >= v.length() {
            throw_(err_outofbounds)
          } else {
            v[n] = x
            t2core_return(())
          }
        }
      }
    },
  )
  t2core_define("array_get", arrow(block, arrow(int, tac(valexpr))), b => {
    n => {
      let v = b.1
      if n < 0 || n >= v.length() {
        throw_(err_outofbounds)
      } else {
        t2core_return(v[n])
      }
    }
  })
  t2core_define(
    "array_blit",
    arrow(block, arrow(int, arrow(block, arrow(int, arrow(int, tac(unit)))))),
    b0 => {
      s0 => {
        b1 => {
          s1 => {
            l => {
              let v0 = b0.1
              let v1 = b1.1
              if !t2core_valid_range(s0, l, v0.length()) ||
                !t2core_valid_range(s1, l, v1.length()) {
                throw_(err_outofbounds)
              } else {
                let tmp = Array::makei(l, i => v0[s0 + i])
                for i in 0..<l {
                  v1[s1 + i] = tmp[i]
                }
                t2core_return(())
              }
            }
          }
        }
      }
    },
  )
  t2core_define(
    "array_fill",
    arrow(block, arrow(int, arrow(int, arrow(valexpr, tac(unit))))),
    b => {
      s => {
        l => {
          v => {
            let d = b.1
            if !t2core_valid_range(s, l, d.length()) {
              throw_(err_outofbounds)
            } else {
              for i in s..<(s + l) {
                d[i] = v
              }
              t2core_return(())
            }
          }
        }
      }
    },
  )
  t2core_define("array_concat", arrow(list(block), ret(valexpr)), l => {
    let res : Array[Valexpr] = []
    for b in l {
      res.append(b.1)
    }
    t2core_v_blk(0, res)
  })
  // Ident
  t2core_define("ident_equal", arrow(ident, arrow(ident, ret(bool))), a => {
    b => a == b
  })
  t2core_define("ident_to_string", arrow(ident, ret(string)), id => id)
  t2core_define("ident_of_string", arrow(string, ret(option(ident))), s => {
    match @clib.Unicode::ident_refutation(s) {
      None => Some(s)
      Some(_) => None
    }
  })
  // Int
  t2core_define("int_equal", arrow(int, arrow(int, ret(bool))), m => n => m == n)
  t2core_define("int_neg", arrow(int, ret(int)), m => -m)
  t2core_define("int_abs", arrow(int, ret(int)), m => m.abs())
  t2core_define("int_compare", arrow(int, arrow(int, ret(int))), m => {
    n => m.compare(n)
  })
  t2core_define("int_add", arrow(int, arrow(int, ret(int))), m => n => m + n)
  t2core_define("int_sub", arrow(int, arrow(int, ret(int))), m => n => m - n)
  t2core_define("int_mul", arrow(int, arrow(int, ret(int))), m => n => m * n)
  t2core_define("int_div", arrow(int, arrow(int, tac(int))), m => {
    n => {
      if n == 0 {
        throw_(err_division_by_zero)
      } else if n == -1 {
        t2core_return(-m)
      } else {
        t2core_return(m / n)
      }
    }
  })
  t2core_define("int_mod", arrow(int, arrow(int, tac(int))), m => {
    n => {
      if n == 0 {
        throw_(err_division_by_zero)
      } else if n == -1 {
        t2core_return(0)
      } else {
        t2core_return(m % n)
      }
    }
  })
  t2core_define("int_asr", arrow(int, arrow(int, ret(int))), m => n => m >> n)
  t2core_define("int_lsl", arrow(int, arrow(int, ret(int))), m => n => m << n)
  t2core_define("int_lsr", arrow(int, arrow(int, ret(int))), m => {
    n => (m.reinterpret_as_uint() >> n).reinterpret_as_int()
  })
  t2core_define("int_land", arrow(int, arrow(int, ret(int))), m => n => m & n)
  t2core_define("int_lor", arrow(int, arrow(int, ret(int))), m => n => m | n)
  t2core_define("int_lxor", arrow(int, arrow(int, ret(int))), m => n => m ^ n)
  t2core_define("int_lnot", arrow(int, ret(int)), m => m ^ -1)
  // Char
  t2core_define("char_of_int", arrow(int, tac(char)), i => {
    if i < 0 || i > 255 {
      let (e, info) = exninfo_capture(@clib.InvalidArgument("Char.chr"))
      throw_(info~, e)
    } else {
      t2core_return(i.to_byte())
    }
  })
  t2core_define("char_to_int", arrow(char, ret(int)), c => c.to_int())
  // String
  t2core_define("string_make", arrow(int, arrow(char, tac(bytes))), n => {
    c => {
      if n < 0 {
        throw_(err_outofbounds)
      } else {
        t2core_return(FixedArray::make(n, c))
      }
    }
  })
  t2core_define("string_length", arrow(bytes, ret(int)), s => s.length())
  t2core_define(
    "string_set",
    arrow(bytes, arrow(int, arrow(char, tac(unit)))),
    s => {
      n => {
        c => {
          if n < 0 || n >= s.length() {
            throw_(err_outofbounds)
          } else {
            s[n] = c
            t2core_return(())
          }
        }
      }
    },
  )
  t2core_define("string_get", arrow(bytes, arrow(int, tac(char))), s => {
    n => {
      if n < 0 || n >= s.length() {
        throw_(err_outofbounds)
      } else {
        t2core_return(s[n])
      }
    }
  })
  t2core_define("string_concat", arrow(bytes, arrow(list(bytes), ret(bytes))), sep => {
    l => t2core_bytes_concat(sep, l)
  })
  t2core_define("string_app", arrow(bytes, arrow(bytes, ret(bytes))), a => {
    b => t2core_bytes_concat(FixedArray::make(0, b'\x00'), @list.List([a, b]))
  })
  t2core_define(
    "string_sub",
    arrow(bytes, arrow(int, arrow(int, tac(bytes)))),
    s => {
      off => {
        len => {
          if !t2core_valid_range(off, len, s.length()) {
            throw_(err_outofbounds)
          } else {
            t2core_return(FixedArray::makei(len, i => s[off + i]))
          }
        }
      }
    },
  )
  t2core_define("string_equal", arrow(bytes, arrow(bytes, ret(bool))), a => {
    b => t2core_bytes_equal(a, b)
  })
  t2core_define("string_compare", arrow(bytes, arrow(bytes, ret(int))), a => {
    b => t2core_bytes_compare(a, b)
  })
  // Pstring
  t2core_define("pstring_max_length", ret(uint63), @kernel.pstring_max_length)
  t2core_define("pstring_to_string", arrow(pstring, ret(bytes)), s => {
    t2core_ltac2_of_bytes(@kernel.pstring_to_string(s))
  })
  t2core_define("pstring_of_string", arrow(bytes, ret(option(pstring))), s => {
    @kernel.pstring_of_string(t2core_bytes_of_ltac2(s))
  })
  t2core_define("pstring_make", arrow(uint63, arrow(uint63, ret(pstring))), n => {
    c => @kernel.pstring_make(n, c)
  })
  t2core_define("pstring_length", arrow(pstring, ret(uint63)), s => {
    @kernel.pstring_length(s)
  })
  t2core_define("pstring_get", arrow(pstring, arrow(uint63, ret(uint63))), s => {
    i => @kernel.pstring_get(s, i)
  })
  t2core_define(
    "pstring_sub",
    arrow(pstring, arrow(uint63, arrow(uint63, ret(pstring)))),
    s => off => len => @kernel.pstring_sub(s, off, len),
  )
  t2core_define("pstring_cat", arrow(pstring, arrow(pstring, ret(pstring))), a => {
    b => @kernel.pstring_cat(a, b)
  })
  t2core_define("pstring_equal", arrow(pstring, arrow(pstring, ret(bool))), a => {
    b => @kernel.pstring_equal(a, b)
  })
  t2core_define("pstring_compare", arrow(pstring, arrow(pstring, ret(int))), a => {
    b => @kernel.pstring_compare(a, b)
  })
}
