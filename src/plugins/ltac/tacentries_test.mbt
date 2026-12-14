// Tests of tacentries.mbt / tacentries_part2.mbt: the typed TACTIC EXTEND
// signatures, tactic_extend / ml_tactic_extend / argument_extend and their
// activation by [Declare ML Module] (through Mltop), Ltac definitions.

///|
/// The message of an error.
fn tent_test_msg(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(e))
}

///|
/// Start a compilation unit if none is started (tests share the process).
fn tent_test_lib() -> Unit raise {
  if @library.Lib::library_dp() == @kernel.DirPath::dummy() {
    let dp = @kernel.DirPath::make(["TacentriesTest"])
    @library.Lib::init()
    @library.Lib::start_compilation(dp, MPfile(dp))
    ignore(@library.Global::start_library(dp))
  }
}

///|
fn tent_test_ist() -> @ltac.InterpSign {
  {
    lfun: @sorted_map.SortedMap::empty(),
    poly: @engine.PolyFlags::default(),
    extra: @ltac.TacStore::empty(),
  }
}

///|
fn tent_test_show_constr(c : @kernel.Constr) -> String {
  match c {
    Var(id) => id
    _ => "?"
  }
}

///|
fn tent_test_show_clause(
  l : @list.List[@ltac.GrammarTacticProdItemExpr[@ltac.Argument]],
) -> String {
  let show_sym = (s : @ltac.Argument) => {
    match s {
      Uentry(a) => "Uentry(" + a.repr() + ")"
      Uentryl(a, n) => "Uentryl(" + a.repr() + ", " + n.to_string() + ")"
      Ulist1(_) => "Ulist1"
      Ulist1sep(_, _) => "Ulist1sep"
      Ulist0(_) => "Ulist0"
      Ulist0sep(_, _) => "Ulist0sep"
      Uopt(_) => "Uopt"
    }
  }
  let items = l
    .to_array()
    .map(p => {
      match p {
        TacTerm(s) => "TacTerm(" + s + ")"
        TacNonTerm(_, (s, id)) =>
          "TacNonTerm(" + show_sym(s) + ", " + id.unwrap_or("-") + ")"
      }
    })
  items.join(" ")
}

///|
test "tacentries: TACTIC EXTEND signature" {
  let constr_tag = @pretyping.Genarg::get_arg_tag(@tactics.wit_constr)
  let seen : Array[String] = []
  let ml = @ltac.Tacentries::ty_ml(
    @ltac.Tacentries::ty_ident(
      "tentfoo",
      @ltac.Tacentries::ty_arg(
        @parsing.Extend::tuentry(constr_tag),
        @ltac.Tacentries::ty_ident("bar", @ltac.Tacentries::ty_nil()),
      ),
    ),
    c => {
      _ist => {
        seen.push(tent_test_show_constr(c))
        @engine.tcl_unit(())
      }
    },
  )
  inspect(
    tent_test_show_clause(@ltac.clause_of_ty_ml(ml)),
    content="TacTerm(tentfoo) TacNonTerm(Uentry(constr), $1) TacTerm(bar)",
  )
  ignore(
    @ltac.eval_of_ty_ml(
      ml,
      @list.List([@ltac.Value::of_constr(Var("x"))]),
      tent_test_ist(),
    ),
  )
  inspect(seen.join(","), content="x")
}

///|
/// The ML tactic name of a tactic of the test plugin.
fn tent_test_ml_entry(name : String, i : Int32) -> @ltac.MlTacticEntry {
  {
    mltac_name: { mltac_plugin: "tent_test_plugin", mltac_tactic: name, },
    mltac_index: i,
  }
}

///|
/// The body of the Ltac definition [id] of the current library, printed
/// structurally.
fn tent_test_ltac_body(id : String) -> String raise {
  let kn = @ltac.locate_tactic(@library.qualid_of_ident(id))
  let for_ml = @ltac.is_ltac_for_ml_tactic(kn)
  let body = match @ltac.interp_ltac(kn) {
    { v: TacFun((vars, { v: TacML(e, args), .. })), .. } =>
      "fun " +
      vars.to_array().map(n => n.to_string()).join(" ") +
      " => ML " +
      e.mltac_name.mltac_tactic +
      "#" +
      e.mltac_index.to_string() +
      "/" +
      args.length().to_string()
    { v: TacFun((vars, { v: TacArg(TacGeneric(_)), .. })), .. } =>
      "fun " + vars.to_array().map(n => n.to_string()).join(" ") + " => val"
    _ => "other"
  }
  body + (if for_ml { " (for ML)" } else { "" })
}

///|
/// [g_ltac.mlg] is not ported yet: give [Pltac.tactic_value] the level that
/// its grammar creates, so that [create_ltac_quotation] can extend it.
fn tent_test_init_tactic_value() -> Unit {
  let rule = @parsing.Procq::rule_next(
    @parsing.Procq::rule_stop(),
    @parsing.Procq::symbol_token(@parsing.CLexer::terminal("numgoals")),
  )
  @parsing.Procq::grammar_extend(
    @ltac.tactic_value,
    @parsing.Procq::fresh(First, [
      (
        None,
        None,
        [@parsing.Procq::production_make(rule, _ => _ => TacNumgoals)],
      ),
    ]),
    ignore_kw=false,
  )
}

///|
test "tacentries: tactic_extend, ml_tactic_extend, argument_extend" {
  let plugin = "tent_test_plugin"
  @vernac.Mltop::declare_static_plugin(plugin)
  // A tactic made of a name only: a true Ltac definition
  let count = Ref(0)
  @ltac.Tacentries::tactic_extend(plugin, "tentid", level=0, [
    @ltac.Tacentries::ty_ml(
      @ltac.Tacentries::ty_ident("tentid", @ltac.Tacentries::ty_nil()),
      _ist => {
        count.val += 1
        @engine.tcl_unit(())
      },
    ),
  ])
  let tac = @ltac.interp_ml_tactic(tent_test_ml_entry("tentid", 0))
  ignore(tac(@list.List([]), tent_test_ist()))
  inspect(count.val, content="1")
  // A name followed by constr entries: a true Ltac definition, whose
  // arguments are lifted from the environment
  let constr_tag = @pretyping.Genarg::get_arg_tag(@tactics.wit_constr)
  @ltac.Tacentries::tactic_extend(plugin, "tentcst", level=0, [
    @ltac.Tacentries::ty_ml(
      @ltac.Tacentries::ty_ident(
        "tentcst",
        @ltac.Tacentries::ty_arg(
          @parsing.Extend::tuentry(constr_tag),
          @ltac.Tacentries::ty_nil(),
        ),
      ),
      _c => _ist => @engine.tcl_unit(()),
    ),
  ])
  ignore(@ltac.interp_ml_tactic(tent_test_ml_entry("tentcst", 0)))
  // ml_tactic_extend
  let got : Array[Int32] = []
  @ltac.ml_tactic_extend(
    plugin~,
    name="tentml",
    local_=false,
    @ltac.Tacentries::ml_ty_arg(
      @ltac.Tacentries::ml_ty_arg(@ltac.Tacentries::ml_ty_nil()),
    ),
    v1 => {
      v2 => {
        got.push(@ltac.Value::to_int(v1).unwrap_or(-1))
        got.push(@ltac.Value::to_int(v2).unwrap_or(-1))
        @engine.tcl_unit(())
      }
    },
  )
  let tac = @ltac.interp_ml_tactic(tent_test_ml_entry("tentml", 0))
  ignore(
    tac(
      @list.List([@ltac.Value::of_int(1), @ltac.Value::of_int(2)]),
      tent_test_ist(),
    ),
  )
  inspect(got.map(i => i.to_string()).join(","), content="1,2")
  let msg = try {
    ignore(tac(@list.List([@ltac.Value::of_int(1)]), tent_test_ist()))
    "no error"
  } catch {
    e => tent_test_msg(e)
  }
  inspect(
    msg,
    content="Anomaly \"Arity mismatch\" Please report at http://rocq-prover.org/bugs/.",
  )
  // ml_val_tactic_extend
  @ltac.ml_val_tactic_extend(
    plugin~,
    name="tentmlval",
    local_=false,
    @ltac.Tacentries::ml_ty_arg(@ltac.Tacentries::ml_ty_nil()),
    v => @ltac.ftactic_return(v),
  )
  // ARGUMENT EXTEND
  let rules : Array[@parsing.Production[Int32]] = [
    @parsing.Procq::production_make(
      @parsing.Procq::rule_next(
        @parsing.Procq::rule_stop(),
        @parsing.Procq::symbol_token(@parsing.CLexer::terminal("tenttok")),
      ),
      _ => _loc => 42,
    ),
  ]
  let pr : @ltac.RawExtraGenargPrinter[Int32] = _ => {
    _ => _ => _ => _ => v => @lib.int(v)
  }
  let gpr : @ltac.GlobExtraGenargPrinter[Int32] = _ => {
    _ => _ => _ => _ => v => @lib.int(v)
  }
  let tpr : @ltac.ExtraGenargPrinter[Int32] = _ => {
    _ => _ => _ => _ => v => @lib.int(v)
  }
  let arg = @ltac.Tacentries::tactic_argument(
    arg_parsing=@vernac.Vernacextend::arg_rules(rules),
    arg_tag=None,
    arg_intern=@ltac.Tacentries::arg_intern_fun(ist => v => (ist, v + 1)),
    arg_subst=@ltac.Tacentries::arg_subst_fun(_ => v => v * 10),
    arg_interp=@ltac.Tacentries::arg_interp_ret(),
    arg_printer=(pr, gpr, tpr),
  )
  tent_test_init_tactic_value()
  let (wit, entry) = @ltac.Tacentries::argument_extend(
    plugin~,
    name="tent_test_arg",
    ignore_kw=false,
    arg,
  )
  inspect(
    @pretyping.Genarg::argt_name("tent_test_arg")
    .map(a => a.repr())
    .unwrap_or("none"),
    content="tent_test_arg",
  )
  inspect(@parsing.Procq::entry_name(entry), content="tent_test_arg")
  inspect(
    @parsing.Procq::entry_name(@parsing.Procq::genarg_grammar(wit)),
    content="tent_test_arg",
  )
  // The registered internalisation and substitution
  let ist = @interp.empty_glob_sign(
    strict=true,
    @kernel.Env::empty(),
    @engine.empty_binders,
  )
  let (_, g) = @interp.generic_intern(
    ist,
    @pretyping.Genarg::in_gen(@pretyping.Genarg::rawwit(wit), 3),
  )
  inspect(
    @pretyping.Genarg::out_gen(@pretyping.Genarg::glbwit(wit), g),
    content="4",
  )
  inspect(
    @pretyping.Gensubst::substitute(wit)(@kernel.empty_subst, 4),
    content="40",
  )
  // Declare ML Module: the Ltac definitions and the grammar rules
  tent_test_lib()
  let f = @vernac.Mltop::declare_ml_modules(false, @list.List([plugin]))
  @vernac.Mltop::run_interp_fun(f)
  inspect(
    tent_test_ltac_body("tentid"),
    content="fun  => ML tentid#0/0 (for ML)",
  )
  inspect(
    tent_test_ltac_body("tentcst"),
    content="fun $1 => ML tentcst#0/0 (for ML)",
  )
  inspect(
    tent_test_ltac_body("tentml"),
    content="fun arg0 arg1 => ML tentml#0/2 (for ML)",
  )
  inspect(tent_test_ltac_body("tentmlval"), content="fun arg0 => val (for ML)")
  inspect(@parsing.Procq::parse_string(entry, "tenttok"), content="42")
  // The Ltac quotation [tent_test_arg:(tenttok)]
  let q = @parsing.Procq::parse_string(
    @ltac.tactic_value, "tent_test_arg:(tenttok)",
  )
  match q {
    TacGeneric(Some(name), g) => {
      inspect(name, content="tent_test_arg")
      inspect(
        @pretyping.Genarg::out_gen(@pretyping.Genarg::rawwit(wit), g),
        content="42",
      )
    }
    _ => fail("not a TacGeneric")
  }
}

///|
test "tacentries: Tactic Notation with an empty separator" {
  // [CLexer.terminal ""] raises [Failure "empty token."]: a catchable
  // error (the command fails and the session goes on), which no printer
  // handles, so it is printed as an anomaly and [Fail] does not turn it
  // into a success ([CErrors.is_sync_anomaly], as upstream)
  le2e_with("TentEmptySep", t => {
    inspect(
      t.script([
        "Tactic Notation \"tent_sep\" constr_list_sep(l, \"\") := idtac.",
        "Fail Tactic Notation \"tent_sep\" constr_list_sep(l, \" \") := idtac.",
        "Tactic Notation \"tent_sep\" constr_list_sep(l, \",\") := idtac l.",
        "Goal True.", "Proof.", "tent_sep I, I.", "Abort.",
      ]),
      content=(
        #|Tactic Notation "tent_sep" constr_list_sep(l, "") := idtac. => error: Anomaly "Uncaught exception Failure("empty token.")."
        #|Please report at http://rocq-prover.org/bugs/.
        #|Fail Tactic Notation "tent_sep" constr_list_sep(l, " ") := idtac. => error: Anomaly "Uncaught exception Failure("empty token.")."
        #|Please report at http://rocq-prover.org/bugs/.
        #|tent_sep I, I. => Info: |I I
      ),
    )
  })
}
