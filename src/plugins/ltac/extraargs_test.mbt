// Tests of extraargs.mlg: the grammar of the arguments of ARGUMENT EXTEND
// (activated by [Declare ML Module "rocq-runtime.plugins.ltac"]), their
// printers, [occurrences_of], the interpretation of [occurrences] and
// [strategy_level_or_var], and the generic quotations.

///|
let eargs_test_ready : Ref[Bool] = Ref(false)

///|
/// Start a compilation unit if none is started and activate the Ltac
/// plugin (once: tests share the process).
fn eargs_test_init() -> Unit raise {
  if @library.Lib::library_dp() == @kernel.DirPath::dummy() {
    let dp = @kernel.DirPath::make(["ExtraargsTest"])
    @library.Lib::init()
    @library.Lib::start_compilation(dp, MPfile(dp))
    ignore(@library.Global::start_library(dp))
  }
  if !eargs_test_ready.val {
    eargs_test_ready.val = true
    let f = @vernac.Mltop::declare_ml_modules(
      false,
      @list.List([@ltac.ltac_plugin_name]),
    )
    @vernac.Mltop::run_interp_fun(f)
  }
}

///|
/// The message of an error.
fn eargs_test_msg(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
fn eargs_test_pp(pp : @lib.Pp) -> String {
  @lib.string_of_ppcmds(pp)
}

///|
/// Parse [s] with [e] (the whole string must be consumed).
fn[A] eargs_test_parse(e : @parsing.Entry[A], s : String) -> A raise {
  eargs_test_init()
  @parsing.Procq::parse_string(e, s)
}

///|
/// The raw printer of a generic argument of witness [wit].
fn[R, G, T] eargs_test_pr_raw(
  wit : @pretyping.GenargType[R, G, T],
  v : R,
) -> String raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  eargs_test_pp(
    @printing.pr_raw_generic(
      env,
      sigma,
      @pretyping.Genarg::in_gen(@pretyping.Genarg::rawwit(wit), v),
    ),
  )
}

///|
/// Parse a tactic of [simple_tactic] and print it back.
fn eargs_test_tac(s : String) -> String raise {
  eargs_test_init()
  let t = @parsing.Procq::parse_string(@ltac.simple_tactic, s)
  let env = @library.Global::env()
  eargs_test_pp(@ltac.pr_raw_tactic(env, @engine.EvarMap::from_env(env), t))
}

///|
test "extraargs: orient, natural, rename" {
  inspect(eargs_test_parse(@ltac.orient, "->"), content="true")
  inspect(eargs_test_parse(@ltac.orient, "<-"), content="false")
  inspect(eargs_test_parse(@ltac.orient, ""), content="true")
  inspect(eargs_test_pp(@ltac.pr_orient(true)), content="")
  inspect(eargs_test_pp(@ltac.pr_orient(false)), content=" <-")
  inspect(eargs_test_pr_raw(@ltac.wit_orient, false), content=" <-")
  inspect(eargs_test_parse(@ltac.natural, "42"), content="42")
  inspect(eargs_test_pr_raw(@ltac.wit_natural, 42), content="42")
  debug_inspect(
    eargs_test_parse(@ltac.rename, "x into y"),
    content=(
      #|("x", "y")
    ),
  )
  inspect(eargs_test_pr_raw(@ltac.wit_rename, ("x", "y")), content="x into y")
}

///|
test "extraargs: occurrences" {
  let o = eargs_test_parse(@ltac.occurrences, "1 2 -3")
  inspect(eargs_test_pp(@ltac.pr_occurrences(o)), content="1 2 -3")
  inspect(eargs_test_pr_raw(@ltac.wit_occurrences, o), content="1 2 -3")
  let o = eargs_test_parse(@ltac.occurrences, "H")
  inspect(o is ArgVar({ v: "H", .. }), content="true")
  inspect(eargs_test_pp(@ltac.pr_occurrences(o)), content="H")
  let show = (l : Array[Int32]) => {
    let o = @ltac.occurrences_of(@list.List(l)) catch {
      e => return eargs_test_msg(e)
    }
    match o {
      NoOccurrences => "NoOccurrences"
      AllOccurrencesBut(l) => "AllOccurrencesBut \{@debug.to_string(l)}"
      OnlyOccurrences(l) => "OnlyOccurrences \{@debug.to_string(l)}"
      _ => "?"
    }
  }
  inspect(show([]), content="NoOccurrences")
  inspect(
    show([1, 2]),
    content=(
      #|OnlyOccurrences <List: [1, 2]>
    ),
  )
  inspect(
    show([-1, -2]),
    content=(
      #|AllOccurrencesBut <List: [1, 2]>
    ),
  )
  inspect(show([1, -2]), content="Illegal negative occurrence number.")
}

///|
test "extraargs: hloc" {
  let pr = (s : String) => {
    eargs_test_pp(@ltac.pr_hloc(eargs_test_parse(@ltac.hloc, s)))
  }
  inspect(pr(""), content="")
  inspect(pr("in |- *"), content="")
  inspect(pr("in H"), content="in H")
  inspect(pr("in (type of H)"), content="in (type of H)")
  inspect(pr("in (value of H)"), content="in (value of H)")
}

///|
test "extraargs: test_lpar_id_colon, strategy_level" {
  // the lookahead consumes nothing
  let lk = (s : String) => {
    eargs_test_parse(@ltac.test_lpar_id_colon, s) catch {
      e => return "error: " + eargs_test_msg(e)
    }
    "ok"
  }
  inspect(lk("(x : nat)"), content="ok")
  inspect(
    lk("(x := nat)"),
    content=(
      #|error: Syntax error: illegal begin of test_lpar_id_colon.
    ),
  )
  inspect(
    lk("(1 : nat)"),
    content=(
      #|error: Syntax error: illegal begin of test_lpar_id_colon.
    ),
  )
  inspect(
    eargs_test_pp(
      @printing.pr_raw_generic(
        @library.Global::env(),
        @engine.EvarMap::from_env(@library.Global::env()),
        @pretyping.Genarg::in_gen(
          @pretyping.Genarg::rawwit(@ltac.wit_strategy_level),
          eargs_test_parse(@ltac.strategy_level, "transparent"),
        ),
      ),
    ),
    content="transparent",
  )
  inspect(
    eargs_test_pr_raw(
      @ltac.wit_strategy_level,
      eargs_test_parse(@ltac.strategy_level, "opaque"),
    ),
    content="opaque",
  )
  inspect(
    eargs_test_pr_raw(
      @ltac.wit_strategy_level,
      eargs_test_parse(@ltac.strategy_level, "5"),
    ),
    content="5",
  )
  inspect(
    eargs_test_pr_raw(
      @ltac.wit_strategy_level_or_var,
      eargs_test_parse(@ltac.strategy_level_or_var, "expand"),
    ),
    content="expand",
  )
  inspect(
    eargs_test_pr_raw(
      @ltac.wit_strategy_level_or_var,
      eargs_test_parse(@ltac.strategy_level_or_var, "lvl"),
    ),
    content="lvl",
  )
}

///|
test "extraargs: by_arg_tac, in_clause, glob, lconstr through tactics" {
  inspect(eargs_test_tac("symmetry in H"), content="symmetry in H")
  inspect(eargs_test_tac("symmetry in H |- *"), content="symmetry in H |- *")
  inspect(eargs_test_tac("symmetry in * |-"), content="symmetry in * |-")
  let by = eargs_test_parse(@ltac.by_arg_tac, "by reflexivity")
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  inspect(
    eargs_test_pp(
      @ltac.pr_by_arg_tac(
        env,
        sigma,
        (env, sigma, _, t) => @ltac.pr_raw_tactic(env, sigma, t),
        by,
      ),
    ),
    content="by reflexivity",
  )
  inspect(eargs_test_parse(@ltac.by_arg_tac, "") is None, content="true")
  inspect(eargs_test_pr_raw(@ltac.wit_by_arg_tac, None), content="")
  // [glob] is [constr] (level 8): the application is not parsed
  let c = eargs_test_parse(@ltac.glob, "f x (g y)")
  inspect(eargs_test_pr_raw(@ltac.wit_glob, c), content="f")
  let c = eargs_test_parse(@ltac.glob, "(f x (g y))")
  inspect(
    eargs_test_pr_raw(@ltac.wit_glob, c),
    content=(
      #|(f x (g y))
    ),
  )
  let c = eargs_test_parse(@ltac.lglob, "fun x => x")
  inspect(
    eargs_test_pr_raw(@ltac.wit_lglob, c),
    content=(
      #|(fun x => x)
    ),
  )
  let c = eargs_test_parse(@ltac.lconstr, "fun x => x")
  inspect(eargs_test_pr_raw(@ltac.wit_lconstr, c), content="fun x => x")
}

///|
/// Parse a tactic ([Pltac.tactic_eoi]) and print it back.
fn eargs_test_ltac(s : String) -> String {
  try {
    eargs_test_init()
    let t = @parsing.Procq::parse_string(@ltac.tactic_eoi, s)
    let env = @library.Global::env()
    eargs_test_pp(@ltac.pr_raw_tactic(env, @engine.EvarMap::from_env(env), t))
  } catch {
    e => "error: " + eargs_test_msg(e)
  }
}

///|
test "extraargs: generic quotations" {
  let cases = [
    "let x := integer:(3) in idtac", "let x := string:(\"s\") in idtac", "let x := smart_global:(f) in idtac",
    "let x := ident:(y) in idtac", "let x := reference:(f) in idtac", "let x := uconstr:(f y) in idtac",
    "let x := constr:(fun y => y) in idtac", "let x := ipattern:([a b]) in idtac",
    "let x := open_constr:(f _) in idtac", "let x := ltac:(idtac) in x", "let x := orient:(<-) in idtac",
    "let x := natural:(4) in idtac", "let x := occurrences:(1 2) in idtac", "let x := hloc:(in (type of H)) in idtac",
    "let x := in_clause:(H |- *) in idtac", "let x := strategy_level:(opaque) in idtac",
    "let x := lconstr:(fun y => y) in idtac",
  ]
  let out = StringBuilder::StringBuilder()
  for s in cases {
    out.write_string(s + " => " + eargs_test_ltac(s) + "\n")
  }
  inspect(
    out.to_string(),
    content=(
      #|let x := integer:(3) in idtac => let x := 3 in
      #|idtac
      #|let x := string:("s") in idtac => let x := string:("s") in
      #|idtac
      #|let x := smart_global:(f) in idtac => let x := smart_global:(f) in
      #|idtac
      #|let x := ident:(y) in idtac => let x := ident:(y) in
      #|idtac
      #|let x := reference:(f) in idtac => let x := ref:(f) in
      #|idtac
      #|let x := uconstr:(f y) in idtac => let x := uconstr:((f y)) in
      #|idtac
      #|let x := constr:(fun y => y) in idtac => let x := constr:((fun y => y)) in
      #|idtac
      #|let x := ipattern:([a b]) in idtac => let x := simple_intropattern:([a b]) in
      #|idtac
      #|let x := open_constr:(f _) in idtac => let x := open_constr:((f _)) in
      #|idtac
      #|let x := ltac:(idtac) in x => let x := idtac in
      #|x
      #|let x := orient:(<-) in idtac => let x := orient:( <-) in
      #|idtac
      #|let x := natural:(4) in idtac => let x := natural:(4) in
      #|idtac
      #|let x := occurrences:(1 2) in idtac => let x := occurrences:(1 2) in
      #|idtac
      #|let x := hloc:(in (type of H)) in idtac => let x := hloc:(in (type of H)) in
      #|idtac
      #|let x := in_clause:(H |- *) in idtac => let x := in_clause:(H |- *) in
      #|idtac
      #|let x := strategy_level:(opaque) in idtac => let x := strategy_level:(opaque) in
      #|idtac
      #|let x := lconstr:(fun y => y) in idtac => let x := lconstr:(fun y => y) in
      #|idtac
      #|
    ),
  )
}
