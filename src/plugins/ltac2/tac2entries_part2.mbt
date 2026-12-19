// Port of plugins/ltac2/tac2entries.ml (continued): the printer of uncaught
// Ltac2 exceptions and backtraces, the printing and Locate commands,
// calling Ltac2 tactics, the primitive types. See tac2entries.mbt for the
// deviations.

// Toplevel exception --------------------------------------------------------

///|
/// [compact_bt] (option "Ltac2 Backtrace Compact")
let t2entries_compact_bt_opt : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Ltac2", "Backtrace", "Compact"],
  value=true,
) catch {
  e =>
    abort(
      "Tac2entries: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
fn t2entries_compact_bt() -> Bool {
  (t2entries_compact_bt_opt.get)()
}

///|
/// [pr_frame]
fn t2entries_pr_frame(f : Frame) -> @lib.Pp raise {
  match f {
    FrAnon(e) =>
      if t2entries_compact_bt() {
        @lib.str("Call <fun>")
      } else {
        @lib.str("Call {") +
        pr_glbexpr(avoid=@sorted_set.SortedSet::empty(), e) +
        @lib.str("}")
      }
    FrLtac(kn) =>
      @lib.str("Call ") + pr_tacref(@sorted_set.SortedSet::empty(), kn)
    FrPrim(ml) =>
      @lib.str("Prim <") +
      @lib.str(ml.mltac_plugin) +
      @lib.str(":") +
      @lib.str(ml.mltac_tactic) +
      @lib.str(">")
    FrExtn(arg) =>
      if t2entries_compact_bt() {
        @lib.str("Extn <" + arg.tag_repr() + ">")
      } else {
        let obj = interp_ml_object_id(arg.tag_id(), arg.tag_repr())
        let env = @library.Global::env()
        let sigma = @engine.EvarMap::from_env(env)
        @lib.str("Extn ") +
        @lib.str(arg.tag_repr()) +
        @lib.str(":") +
        @lib.spc() +
        (obj.ml_print)(env, sigma, arg)
      }
  }
}

///|
fn t2entries_print_raw_error(
  kn : @kernel.KerName,
  args : Array[Valexpr],
) -> @lib.Pp raise {
  let t_exn = @kernel.KerName::make(rocq_prefix, "exn")
  let v = of_open((kn, args))
  let t : GlbTypexpr[Int32] = GTypRef(Other(t_exn), @list.List([]))
  let c = pr_valexpr(@library.Global::env(), @engine.EvarMap::empty(), v, t)
  @lib.hov(
    0,
    @lib.str("Uncaught Ltac2 exception:") + @lib.spc() + @lib.hov(0, c),
  )
}

///|
fn t2entries_print_error(
  kn : @kernel.KerName,
  args : Array[Valexpr],
) -> @lib.Pp raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let user_print = @kernel.KerName::make(refs_control_prefix, "print_exn")
  let user_print = eval_global(user_print)
  let user_print = to_fun1(of_exn, v => to_option(to_pp, v), user_print)
  let user_print = () => {
    let iexn : IExn = (LtacError(kn, args), exninfo_null)
    let (res, _, _, _, _) = @engine.apply(
      name="ltac2 error printing",
      poly=@engine.PolyFlags::default(),
      env,
      user_print(iexn),
      @engine.proofview_init(sigma, @list.List([])).1,
    )
    res
  }
  let res : Result[@lib.Pp?, Error] = try user_print() catch {
    e => Err(e)
  } noraise {
    r => Ok(r)
  }
  match res {
    Ok(Some(msg)) => msg
    Ok(None) => t2entries_print_raw_error(kn, args)
    Err(e) if @lib.CErrors::noncritical(e) => {
      let e = exninfo_capture(e)
      let ppe = match @lib.Loc::strip(e.0) {
        LtacError(kn2, args2) =>
          // don't use iprint: high risk of looping
          // XXX print the info? currently CErrors.print_extra is not exposed
          t2entries_print_raw_error(kn2, args2)
        _ => exninfo_iprint(e)
      }
      t2entries_print_raw_error(kn, args) +
      @lib.fnl() +
      @lib.hov(2, @lib.str("Custom Ltac2 printer failed:") + @lib.spc() + ppe)
    }
    Err(e) => raise e
  }
}

///|
/// An error raised by a printer of this file, printed as the message.
fn t2entries_in_printer(e : Error) -> @lib.Pp {
  @lib.str("<in exception printer>:") + @lib.spc() + @lib.CErrors::print(e)
}

///|
/// [register_handler] of [LtacError] and the additional error info
/// (Ltac2 backtrace).
fn init_tac2entries_2() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      LtacError(kn, args) =>
        Some(
          t2entries_print_error(kn, args) catch {
            e => t2entries_in_printer(e)
          },
        )
      _ => None
    }
  })
  @lib.CErrors::register_additional_error_info(e => {
    // [Proofview]'s [TacticFailure e] is printed by its handler as
    // [CErrors.print e], which prints the backtrace (the info recorded
    // for [e] is also the one of [TacticFailure e], see tac2bt.mbt);
    // upstream, [Exninfo.info] consumes the info at the first lookup, so
    // the backtrace is printed once
    if @lib.Loc::strip(e) is @engine.TacticFailure(_) {
      return None
    }
    // The info of a fatal error (raised by [throw], upstream the info of
    // the last raise, which the toplevel's [Exninfo.capture] consumes) is
    // consumed, also when the backtrace is not printed, so that its fatal
    // flag does not stick to a later raise of the same error. Other infos
    // are only read: the info of [e] in [TacticFailure e] (a failure of the
    // tactic monad, whose info upstream travels with it) is also read by
    // the [CErrors] handler of [TacticFailure] when [CErrors.is_handled]
    // runs it, before the error is printed.
    let info = exninfo_info(e)
    if info.fatal {
      ignore(exninfo_take(e))
    }
    if print_ltac2_backtrace.val {
      let bt = info.get_backtrace()
      match bt {
        None => None
        Some(bt) => {
          let bt = bt.rev()
          let pp = (fn() raise {
            @lib.str("Backtrace:") +
            @lib.fnl() +
            t2entries_prlist_with_sep(@lib.fnl, t2entries_pr_frame, bt) +
            @lib.fnl()
          })() catch {
            e => t2entries_in_printer(e)
          }
          Some(pp)
        }
      }
    } else {
      None
    }
  })
}

// Printing ------------------------------------------------------------------

///|
fn t2entries_print_constant(
  print_def~ : Bool,
  qid : @library.Qualid,
  info? : CompileInfo,
  data : GlobalData,
) -> @lib.Pp raise {
  let e = data.gdata_expr
  let (_, t) = data.gdata_type
  let ismut = if data.gdata_mutable {
    @lib.spc() + @lib.str("(* mutable *)")
  } else {
    @lib.mt()
  }
  let history = if !print_def {
    @lib.mt()
  } else {
    match data.gdata_mutation_history {
      Empty => @lib.mt()
      mods => {
        let pr_one = (mp : @kernel.ModPath) => {
          let qid = @library.Nametab::shortest_qualid_of_module(mp) catch {
            @library.NotFound =>
              @library.Nametab::shortest_qualid_of_dir(DirOpenModule(mp)) catch {
                @library.NotFound =>
                  @library.Nametab::shortest_qualid_of_dir(DirOpenModtype(mp))
              }
          }
          @library.pr_qualid(qid)
        }
        let redef = t2entries_prlist_with_sep(@lib.fnl, pr_one, mods)
        @lib.fnl() + @lib.str("Redefined by:") + @lib.fnl() + redef
      }
    }
  }
  let name = int_name()
  let def = if print_def {
    @lib.fnl() +
    @lib.hov(
      2,
      @library.pr_qualid(qid) +
      @lib.spc() +
      @lib.str(":=") +
      @lib.spc() +
      pr_glbexpr(avoid=@sorted_set.SortedSet::empty(), e),
    )
  } else {
    @lib.mt()
  }
  let info = match info {
    None => @lib.mt()
    Some(info) =>
      @lib.fnl() +
      @lib.fnl() +
      @lib.hov(2, @lib.str("Compiled as") + @lib.spc() + @lib.str(info.source))
  }
  @lib.hov(
    0,
    @lib.hov(
      2,
      @library.pr_qualid(qid) +
      @lib.spc() +
      @lib.str(":") +
      @lib.spc() +
      pr_glbtype(name, t) +
      ismut,
    ) +
    def +
    info +
    history,
  )
}

///|
fn t2entries_print_type(
  print_def~ : Bool,
  qid : @library.Qualid,
  kn : @kernel.KerName,
) -> @lib.Pp raise {
  let (nparams, data) = interp_type(kn)
  let name = int_name()
  let params : @list.List[GlbTypexpr[Int32]] = t2entries_list_init(nparams, i => {
    GTypVar(i)
  })
  let pr_glbtype_name = (t : GlbTypexpr[Int32]) => pr_glbtype(name, t)
  let ty = match params {
    Empty => @library.pr_qualid(qid)
    More(t, tail=Empty) =>
      pr_glbtype(name, t) + @lib.spc() + @library.pr_qualid(qid)
    _ =>
      @lib.surround(
        t2entries_prlist_with_sep(@lib.pr_comma, pr_glbtype_name, params),
      ) +
      @lib.spc() +
      @library.pr_qualid(qid)
  }
  let def = if !print_def || data is GTydDef(None) {
    @lib.mt()
  } else {
    @lib.spc() +
    @lib.str(":= ") +
    (match data {
      GTydDef(None) => abort("Tac2entries.print_type: assertion failed")
      GTydDef(Some(t)) => pr_glbtype(name, t)
      GTydAlg({ galg_constructors: Empty, .. }) => @lib.str("[ ]")
      GTydAlg({ galg_constructors: ctors, .. }) => {
        let pr_ctor = (
          c : (@lib.UserWarn?, String, @list.List[GlbTypexpr[Int32]]),
        ) => {
          let (_, id, argtys) = c
          // XXX print warning atrtribute?
          @lib.hov(
            0,
            @lib.str(id) +
            (if argtys.is_empty() {
              @lib.mt()
            } else {
              @lib.spc() +
              @lib.surround(
                t2entries_prlist_with_sep(
                  @lib.pr_comma, pr_glbtype_name, argtys,
                ),
              )
            }),
          )
        }
        @lib.hv(
          0,
          @lib.str("[ ") +
          t2entries_prlist_with_sep(
            () => @lib.spc() + @lib.str("| "),
            pr_ctor,
            ctors,
          ) +
          @lib.str(" ]"),
        )
      }
      GTydRec(fields) => {
        let pr_field = (f : (String, Bool, GlbTypexpr[Int32])) => {
          let (id, ismut, t) = f
          @lib.hov(
            0,
            (if ismut { @lib.str("mutable ") } else { @lib.mt() }) +
            @lib.str(id) +
            @lib.spc() +
            @lib.str(": ") +
            pr_glbtype(name, t),
          ) +
          @lib.str(";")
        }
        @lib.hv(
          2,
          @lib.str("{ ") +
          t2entries_prlist_with_sep(@lib.spc, pr_field, fields) +
          @lib.str(" }"),
        )
      }
      GTydOpn => {
        // [KerName.Map.bindings] (HMap order, reversed)
        let ctors = @list.List(
          find_all_constructors_in_type(kn).to_array().rev(),
        )
        if ctors.is_empty() {
          @lib.str("[ .. ]")
        } else {
          let pr_ctor = (c : (@kernel.KerName, ConstructorData)) => {
            let (ckn, cdata) = c
            let argtys = cdata.cdata_args
            @lib.hov(
              0,
              pr_constructor(ckn) +
              (if argtys.is_empty() {
                @lib.mt()
              } else {
                @lib.spc() +
                @lib.surround(
                  t2entries_prlist_with_sep(
                    @lib.pr_comma, pr_glbtype_name, argtys,
                  ),
                )
              }),
            )
          }
          @lib.hov(
            0,
            @lib.str("[ ..") +
            @lib.spc() +
            @lib.str("| ") +
            t2entries_prlist_with_sep(
              () => @lib.spc() + @lib.str("| "),
              pr_ctor,
              ctors,
            ) +
            @lib.str(" ]"),
          )
        }
      }
    })
  }
  @lib.hov(2, ty + def)
}

///|
fn t2entries_print_tacref(
  print_def~ : Bool,
  qid : @library.Qualid,
  r : Tacref,
) -> @lib.Pp raise {
  match r {
    TacConstant(kn) => {
      let data = interp_global(kn)
      let info = get_compiled_global(kn).map(p => p.0)
      t2entries_print_constant(print_def~, qid, data, info?)
    }
    TacAbbrev(kn) => {
      let { abbrev_body: body, .. } = interp_abbrev(kn)
      @lib.str("Notation") +
      @lib.spc() +
      @library.pr_qualid(qid) +
      @lib.str(" :=") +
      @lib.spc() +
      pr_glbexpr_gen(E5, avoid=@sorted_set.SortedSet::empty(), body)
    }
  }
}

///|
fn t2entries_print_constructor(
  qid : @library.Qualid,
  kn : @kernel.KerName,
) -> @lib.Pp raise {
  let cdata = interp_constructor(kn)
  let name = int_name()
  let ty : GlbTypexpr[Int32] = GTypRef(
    Other(cdata.cdata_type),
    t2entries_list_init(cdata.cdata_prms, i => GTypVar(i)),
  )
  let ty = cdata.cdata_args.rev().fold(init=ty, (ty, arg) => GTypArrow(arg, ty))
  @library.pr_qualid(qid) + @lib.spc() + @lib.str(": ") + pr_glbtype(name, ty)
}

///|
let t2entries_locatable_ltac2 : String = "Ltac2"

///|
/// [ltac2_object]
priv enum T2entriesLtac2Object {
  L2Type(@kernel.KerName)
  L2Constructor(@kernel.KerName)
  L2TacRef(Tacref)
}

///|
fn t2entries_locate_object(qid : @library.Qualid) -> T2entriesLtac2Object raise {
  L2Type(locate_type(qid)) catch {
    e if t2entries_is_not_found(e) =>
      L2Constructor(locate_constructor(qid)) catch {
        e if t2entries_is_not_found(e) => L2TacRef(locate_ltac(qid))
        e => raise e
      }
    e => raise e
  }
}

///|
fn t2entries_locate_all_object(
  qid : @library.Qualid,
) -> @list.List[T2entriesLtac2Object] {
  // OCaml evaluates the operands of [@] right to left
  let tacs = locate_extended_all_ltac(qid).map(x => L2TacRef(x))
  let ctors = locate_extended_all_constructor(qid).map(x => L2Constructor(x))
  let types = locate_extended_all_type(qid).map(x => L2Type(x))
  types.concat(ctors.concat(tacs))
}

///|
fn t2entries_shortest_qualid_of_object(
  o : T2entriesLtac2Object,
) -> @library.Qualid raise {
  match o {
    L2Type(kn) => shortest_qualid_of_type(kn)
    L2Constructor(kn) => shortest_qualid_of_constructor(kn)
    L2TacRef(kn) => shortest_qualid_of_ltac(@sorted_set.SortedSet::empty(), kn)
  }
}

///|
fn t2entries_path_of_object(
  o : T2entriesLtac2Object,
) -> @library.FullPath raise {
  match o {
    L2Type(kn) => path_of_type(kn)
    L2Constructor(kn) => path_of_constructor(kn)
    L2TacRef(kn) => path_of_ltac(kn)
  }
}

///|
fn t2entries_print_object(
  print_def~ : Bool,
  qid : @library.Qualid,
  o : T2entriesLtac2Object,
) -> @lib.Pp raise {
  match o {
    L2Type(kn) =>
      @lib.str("Ltac2 Type") +
      @lib.spc() +
      t2entries_print_type(print_def~, qid, kn)
    L2Constructor(kn) =>
      @lib.str("Ltac2 constructor") +
      @lib.spc() +
      t2entries_print_constructor(qid, kn)
    L2TacRef(kn) =>
      @lib.str("Ltac2 ") + t2entries_print_tacref(print_def~, qid, kn)
  }
}

///|
/// [register_locatable locatable_ltac2 ...]
fn init_tac2entries_3() -> Unit {
  let locate = (qid : @library.Qualid) => {
    Some((qid, t2entries_locate_object(qid))) catch {
      e if t2entries_is_not_found(e) => None
      e => raise e
    }
  }
  let locate_all : (@library.Qualid) -> @list.List[
    (@library.Qualid, T2entriesLtac2Object),
  ] raise = qid => t2entries_locate_all_object(qid).map(x => (qid, x))
  let shortest_qualid = (qk : (@library.Qualid, T2entriesLtac2Object)) => {
    t2entries_shortest_qualid_of_object(qk.1)
  }
  let name = (qk : (@library.Qualid, T2entriesLtac2Object)) => {
    let kn = qk.1
    let hdr = match kn {
      L2Type(_) => @lib.str("Ltac2 Type")
      L2TacRef(TacConstant(_)) => @lib.str("Ltac2")
      L2TacRef(TacAbbrev(_)) => @lib.str("Ltac2 Notation")
      L2Constructor(_) => @lib.str("Ltac2 Constructor")
    }
    hdr + @lib.spc() + @library.pr_path(t2entries_path_of_object(kn))
  }
  let print = (qk : (@library.Qualid, T2entriesLtac2Object)) => {
    t2entries_print_object(print_def=true, qk.0, qk.1)
  }
  let about = (qk : (@library.Qualid, T2entriesLtac2Object)) => {
    t2entries_print_object(print_def=false, qk.0, qk.1)
  }
  @vernac.register_locatable(t2entries_locatable_ltac2, {
    locate,
    locate_all,
    shortest_qualid,
    name,
    print,
    about,
  })
}

///|
/// [print_located_tactic qid]: display the absolute name of a tactic.
pub fn print_located_tactic(qid : @library.Qualid) -> Unit raise {
  @lib.Feedback::msg_notice(
    @vernac.print_located_other(
      @library.Global::env(),
      t2entries_locatable_ltac2,
      qid,
    ),
  )
}

///|
/// [print_ltac2 qid]: display the definition of a tactic.
pub fn print_ltac2(qid : @library.Qualid) -> Unit raise {
  if is_constructor(qid) {
    let kn = locate_constructor(qid) catch {
      e if t2entries_is_not_found(e) =>
        @lib.CErrors::user_err(
          loc?=qid.loc,
          @lib.str("Unknown constructor ") + @library.pr_qualid(qid),
        )
      e => raise e
    }
    @lib.Feedback::msg_notice(t2entries_print_constructor(qid, kn))
  } else {
    let kn = locate_ltac(qid) catch {
      e if t2entries_is_not_found(e) =>
        @lib.CErrors::user_err(
          loc?=qid.loc,
          @lib.str("Unknown tactic ") + @library.pr_qualid(qid),
        )
      e => raise e
    }
    @lib.Feedback::msg_notice(t2entries_print_tacref(print_def=true, qid, kn))
  }
}

///|
/// [print_ltac2_type qid]: display the definition of a type.
pub fn print_ltac2_type(qid : @library.Qualid) -> Unit raise {
  let kn = locate_type(qid) catch {
    e if t2entries_is_not_found(e) =>
      @lib.CErrors::user_err(
        loc?=qid.loc,
        @lib.str("Unknown Ltac2 type ") + @library.pr_qualid(qid),
      )
    e => raise e
  }
  @lib.Feedback::msg_notice(t2entries_print_type(print_def=true, qid, kn))
}

///|
/// [print_signatures ()]: print types of all definitions in scope.
pub fn print_signatures() -> Unit raise {
  let entries = globals().to_array()
  entries.sort_by((e1, e2) => @kernel.KerName::raw_compare(e1.0, e2.0))
  let entries = @list.List(entries)
  let map = (p : (@kernel.KerName, GlobalData)) => {
    let (kn, entry) = p
    let qid = Some(
      shortest_qualid_of_ltac(@sorted_set.SortedSet::empty(), TacConstant(kn)),
    ) catch {
      e if t2entries_is_not_found(e) => None
      e => raise e
    }
    match qid {
      None => None
      Some(qid) => Some((qid, entry))
    }
  }
  let entries = entries.filter_map(map)
  let pr_entry = (p : (@library.Qualid, GlobalData)) => {
    let (qid, data) = p
    @lib.hov(2, t2entries_print_constant(print_def=false, qid, data))
  }
  @lib.Feedback::msg_notice(
    t2entries_prlist_with_sep(@lib.fnl, pr_entry, entries),
  )
}

///|
/// [typecheck_expr e]
pub fn typecheck_expr(e : RawTacexpr) -> Unit raise {
  let (e, (_, t)) = intern(
    strict=false,
    @engine.empty_binders,
    @list.List([]),
    e,
  )
  let name = int_name()
  let pp = pr_glbexpr_gen(E5, avoid=@sorted_set.SortedSet::empty(), e) +
    @lib.spc() +
    @lib.str(":") +
    @lib.spc() +
    pr_glbtype(name, t)
  @lib.Feedback::msg_notice(pp)
}

///|
/// [globalize_expr e]
pub fn globalize_expr(e : RawTacexpr) -> Unit raise {
  let avoid = @sorted_set.SortedSet::empty()
  let (e, _t, _errors) = intern_accumulate_errors(
    strict=false,
    @list.List([]),
    e,
  )
  // XXX print type and errors?
  @lib.Feedback::msg_notice(pr_glbexpr_gen(E5, avoid~, e))
}

// Calling tactics -----------------------------------------------------------

///|
/// [ltac2_interp e] (the tactic interpreter registered to ComTactic)
fn t2entries_ltac2_interp_tac(e : RawTacexpr) -> @engine.Tactic[Unit] raise {
  let loc = e.loc
  let (e, t) = intern(strict=false, @engine.empty_binders, @list.List([]), e)
  check_unit(loc?, t)
  let tac = interp(empty_environment, e)
  @engine.tcl_ignore(tac)
}

///|
/// [let ComTactic.Interpreter ltac2_interp = ComTactic.register_tactic_interpreter
/// "rocq-runtime.plugins.ltac2" ltac2_interp]
let t2entries_ltac2_interpreter : @vernac.TacticInterpreter[RawTacexpr] = @vernac.register_tactic_interpreter(
  "rocq-runtime.plugins.ltac2",
  e => t2entries_ltac2_interp_tac(e),
) catch {
  _ =>
    abort(
      "Anomaly: Dyn.create: the tactic interpreter rocq-runtime.plugins.ltac2 is already registered",
    )
}

///|
fn t2entries_ltac2_interp(e : RawTacexpr) -> @vernac.Interpretable {
  match t2entries_ltac2_interpreter {
    Interpreter(f) => f(e)
  }
}

///|
/// [call ~pstate g ~with_end_tac tac]: evaluate a tactic expression in the
/// current environment.
pub fn call(
  pstate~ : @vernac.DeclareProof,
  g : @proofs.GoalSelect?,
  with_end_tac~ : @lib.CAst[Bool],
  tac : RawTacexpr,
) -> @vernac.DeclareProof raise {
  let g = match g {
    Some(g) => g
    None => @proofs.get_default_goal_selector()
  }
  @vernac.solve(
    pstate~,
    with_end_tac~,
    g,
    info=None,
    t2entries_ltac2_interp(tac),
  )
}

///|
/// [call_par ~pstate tac]
pub fn call_par(
  pstate~ : @vernac.DeclareProof,
  tac : RawTacexpr,
) -> @vernac.DeclareProof raise {
  @vernac.solve_parallel(
    pstate~,
    info=None,
    t2entries_ltac2_interp(tac),
    abstract_=false,
  )
}

// Primitive algebraic types than can't be defined Rocq-side ------------------

///|
fn t2entries_register_prim_alg(
  name : String,
  params : Int32,
  def : @list.List[(String, @list.List[GlbTypexpr[Int32]])],
) -> Unit raise {
  let id = name
  let def = def.map(p => (None, p.0, p.1))
  let getn = (
    acc : (Int32, Int32),
    c : (@lib.UserWarn?, String, @list.List[GlbTypexpr[Int32]]),
  ) => {
    let (const_, nonconst) = acc
    match c.2 {
      Empty => (const_ + 1, nonconst)
      More(_, ..) => (const_, nonconst + 1)
    }
  }
  let (nconst, nnonconst) = def.fold(init=(0, 0), getn)
  let alg : GlbAlgType = {
    galg_constructors: def,
    galg_nconst: nconst,
    galg_nnonconst: nnonconst,
  }
  let def = (params, GTydAlg(alg))
  let def : T2entriesTypdef = {
    typdef_local: false,
    typdef_abstract: false,
    typdef_expr: def,
  }
  @library.Lib::add_leaf(t2entries_in_typ_def(id, def))
}

///|
fn t2entries_rocq_def(n : String) -> @kernel.KerName {
  @kernel.KerName::make(rocq_prefix, n)
}

///|
fn t2entries_def_unit() -> T2entriesTypdef {
  {
    typdef_local: false,
    typdef_abstract: false,
    typdef_expr: (0, GTydDef(Some(GTypRef(Tuple(0), @list.List([]))))),
  }
}

///|
fn t2entries_t_list() -> @kernel.KerName {
  t2entries_rocq_def("list")
}

///|
/// The primitive types [unit] and [list], declared when the plugin is
/// loaded.
fn init_tac2entries_4() -> Unit {
  let obj = () => {
    let unit = "unit"
    @library.Lib::add_leaf(t2entries_in_typ_def(unit, t2entries_def_unit()))
    t2entries_register_prim_alg(
      "list",
      1,
      @list.List([
        ("[]", @list.List([])),
        (
          "::",
          @list.List([
            GTypVar(0),
            GTypRef(Other(t2entries_t_list()), @list.List([GTypVar(0)])),
          ]),
        ),
      ]),
    )
  }
  @vernac.Mltop::declare_cache_obj_full(
    @vernac.Mltop::interp_only_obj(obj),
    "rocq-runtime.plugins.ltac2",
  )
}
