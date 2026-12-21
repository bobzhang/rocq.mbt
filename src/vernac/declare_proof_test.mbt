// Tests for declare_part4.mbt / declare_part5.mbt (vernac/declare.ml:
// [Declare.Proof], [Declare.Obls]).

///|
/// [forall P : Prop, P -> P]
fn dclp_t_id_type() -> @kernel.Constr {
  @kernel.Constr::Prod(
    @kernel.BinderAnnot::make(Name("P"), Relevant),
    @kernel.mk_prop,
    @kernel.Constr::Prod(
      @kernel.BinderAnnot::make(Anonymous, Relevant),
      @kernel.Constr::Rel(1),
      @kernel.Constr::Rel(2),
    ),
  )
}

///|
/// [forall P : Prop, P]
fn dclp_t_false_type() -> @kernel.Constr {
  @kernel.Constr::Prod(
    @kernel.BinderAnnot::make(Name("P"), Relevant),
    @kernel.mk_prop,
    @kernel.Constr::Rel(1),
  )
}

///|
/// [intros; assumption]
fn dclp_t_tac() -> @engine.Tactic[Unit] {
  @tactics.tcl_then(@tactics.intros(), @tactics.assumption())
}

///|
fn dclp_t_cst(dp : @kernel.DirPath, name : String) -> @kernel.ConstantBody {
  @library.Global::lookup_constant(@kernel.KerPair::make2(MPfile(dp), name))
}

///|
fn dclp_t_body_kind(cb : @kernel.ConstantBody) -> String {
  match cb.const_body {
    Undef(_) => "Undef"
    Def(_) => "Def"
    OpaqueDef(_) => "OpaqueDef"
    Primitive(_) => "Primitive"
    Symbol(_) => "Symbol"
  }
}

///|
fn dclp_t_start(
  name : String,
  typ : @kernel.Constr,
) -> @vernac.DeclareProof raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let info = @vernac.DeclareInfo::make(kind=IsProof(Theorem))
  let cinfo = @vernac.CInfo::make(name~, typ~)
  @vernac.DeclareProof::start(info~, cinfo~, sigma)
}

///|
test "declare proof: start, by, save (Qed)" {
  let dp = dclp_t_fresh("DclpA")
  let lemma = dclp_t_start("id_lemma", dclp_t_id_type())
  dclp_t_is(@vernac.DeclareProof::get_name(lemma), expected="id_lemma")
  dclp_t_is(@vernac.DeclareProof::get_open_goals(lemma), expected="1")
  dclp_t_is(@vernac.DeclareProof::has_late_init(lemma) is None, expected="true")
  let (lemma, safe) = @vernac.DeclareProof::by(
    @library.Global::env(),
    dclp_t_tac(),
    lemma,
  )
  dclp_t_is(safe, expected="true")
  dclp_t_is(@vernac.DeclareProof::get_open_goals(lemma), expected="0")
  @vernac.DeclareProof::control_only_guard(lemma)
  let grs = @vernac.DeclareProof::save_regular(
    proof=lemma,
    opaque_=Opaque,
    idopt=None,
  )
  dclp_t_is(grs.length(), expected="1")
  let cb = dclp_t_cst(dp, "id_lemma")
  dclp_t_is(dclp_t_body_kind(cb), expected="OpaqueDef")
  dclp_t_is(@kernel.eq_constr(cb.const_type, dclp_t_id_type()), expected="true")
}

///|
test "declare proof: map with run_tactic, Defined, Save with a new name" {
  let dp = dclp_t_fresh("DclpB")
  let lemma = dclp_t_start("tmp_name", dclp_t_id_type())
  let lemma = @vernac.DeclareProof::map(
    f=p => @proofs.Proof::run_tactic(@library.Global::env(), dclp_t_tac(), p).0,
    lemma,
  )
  let (pm, grs) = @vernac.DeclareProof::save(
    pm=@vernac.OblState::empty(),
    proof=lemma,
    opaque_=Transparent,
    idopt=Some(@lib.CAst::make("renamed")),
  )
  dclp_t_is(grs.length(), expected="1")
  dclp_t_is(@vernac.OblState::view(pm).length(), expected="0")
  let cb = dclp_t_cst(dp, "renamed")
  dclp_t_is(dclp_t_body_kind(cb), expected="Def")
}

///|
test "declare proof: saving an incomplete proof" {
  let _ = dclp_t_fresh("DclpC")
  let lemma = dclp_t_start("incomplete", dclp_t_id_type())
  let lemma = @vernac.DeclareProof::by(
      @library.Global::env(),
      @tactics.intros(),
      lemma,
    ).0
  dclp_t_is(@vernac.DeclareProof::get_open_goals(lemma), expected="1")
  let msg = try {
    let _ = @vernac.DeclareProof::save_regular(
      proof=lemma,
      opaque_=Opaque,
      idopt=None,
    )
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  dclp_t_is(
    msg,
    expected=" (in proof incomplete): Attempt to save an incomplete proof\n(there are remaining open goals).",
  )
  // Save with a name is forbidden with more than one constant: here it is
  // allowed, the error is the open goal.
  let msg = try {
    let _ = @vernac.DeclareProof::return_proof(lemma)
    "no error"
  } catch {
    @vernac.DeclareOpenProof(pid, OpenGoals) => "OpenProof " + pid
    _ => "other"
  }
  dclp_t_is(msg, expected="OpenProof incomplete")
}

///|
test "declare proof: admitted" {
  let dp = dclp_t_fresh("DclpD")
  let lemma = dclp_t_start("adm", dclp_t_false_type())
  let pm = @vernac.DeclareProof::save_admitted(
    pm=@vernac.OblState::empty(),
    proof=lemma,
  )
  dclp_t_is(@vernac.OblState::view(pm).length(), expected="0")
  let cb = dclp_t_cst(dp, "adm")
  dclp_t_is(dclp_t_body_kind(cb), expected="Undef")
  dclp_t_is(
    @kernel.eq_constr(cb.const_type, dclp_t_false_type()),
    expected="true",
  )
}

///|
test "declare proof: delayed admitted proof object" {
  let dp = dclp_t_fresh("DclpE")
  let lemma = dclp_t_start("adm2", dclp_t_id_type())
  let lemma = @vernac.DeclareProof::by(
      @library.Global::env(),
      dclp_t_tac(),
      lemma,
    ).0
  let pobj = @vernac.DeclareProof::close_proof(
    opaque_=Opaque,
    keep_body_ucst_separate=false,
    lemma,
  )
  let pm = @vernac.DeclareProof::save_lemma_admitted_delayed(
    pm=@vernac.OblState::empty(),
    proof=pobj,
  )
  dclp_t_is(@vernac.OblState::view(pm).length(), expected="0")
  dclp_t_is(dclp_t_body_kind(dclp_t_cst(dp, "adm2")), expected="Undef")
}

///|
test "declare proof: delayed proved proof object" {
  let dp = dclp_t_fresh("DclpF")
  let lemma = dclp_t_start("prv", dclp_t_id_type())
  let lemma = @vernac.DeclareProof::by(
      @library.Global::env(),
      dclp_t_tac(),
      lemma,
    ).0
  let pobj = @vernac.DeclareProof::close_proof(
    opaque_=Opaque,
    keep_body_ucst_separate=false,
    lemma,
  )
  let _ = @vernac.DeclareProof::save_lemma_proved_delayed(
    pm=@vernac.OblState::empty(),
    proof=pobj,
    idopt=None,
  )
  dclp_t_is(dclp_t_body_kind(dclp_t_cst(dp, "prv")), expected="OpaqueDef")
}

///|
/// [Program Definition name : forall P : Prop, P -> P := ?obl.]: the
/// prepared program and its obligations.
fn dclp_t_program(
  name : String,
) -> (@kernel.Constr, @kernel.Constr, @engine.UState, @vernac.ObligationInfo) raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let typ = dclp_t_id_type()
  let (sigma, ev) = @engine.new_evar(
    env,
    sigma,
    typ,
    src=(
      None,
      QuestionMark({
        qm_obligation: Define(false),
        qm_name: Anonymous,
        qm_record_field: None,
      }),
    ),
  )
  let sigma = match ev {
    Evar(e, _) => sigma.set_obligation_evar(e)
    _ => abort("not an evar")
  }
  let (body, cty, uctx, _, obls) = @vernac.Obls::prepare_obligations(
    name~,
    @engine.PolyFlags::default(),
    types=typ,
    body=ev,
    env,
    sigma,
  )
  (body, cty, uctx, obls)
}

///|
fn dclp_t_add_program(name : String) -> @vernac.OblState raise {
  let (body, cty, uctx, obls) = dclp_t_program(name)
  @vernac.Obls::add_definition(
    pm=@vernac.OblState::empty(),
    info=@vernac.DeclareInfo::make(),
    cinfo=@vernac.CInfo::make(name~, typ=cty),
    opaque_=false,
    uctx~,
    body~,
    obls,
  )
}

///|
fn dclp_t_view(pm : @vernac.OblState) -> String {
  let res : Array[String] = []
  for k, v in @vernac.OblState::view(pm) {
    let obls = v.obligations.map(o => {
      o.name + (if o.solved { "!" } else { "?" })
    })
    res.push(k + " remaining=" + v.remaining.to_string() + " " + obls.join(","))
  }
  res.join("; ")
}

///|
test "declare obls: Next Obligation solved interactively" {
  let dp = dclp_t_fresh("DclpG")
  let pm = dclp_t_add_program("prog")
  dclp_t_is(dclp_t_view(pm), expected="prog remaining=1 prog_obligation_1?")
  let lemma = @vernac.Obls::next_obligation(pm~, None, None)
  dclp_t_is(@vernac.DeclareProof::get_name(lemma), expected="prog_obligation_1")
  dclp_t_is(
    @vernac.DeclareProof::has_late_init(lemma) is Some(NotRequired),
    expected="true",
  )
  let lemma = @vernac.DeclareProof::by(
      @library.Global::env(),
      dclp_t_tac(),
      lemma,
    ).0
  let (pm, grs) = @vernac.DeclareProof::save(
    pm~,
    proof=lemma,
    opaque_=Transparent,
    idopt=None,
  )
  dclp_t_is(grs.length(), expected="1")
  dclp_t_is(dclp_t_view(pm), expected="")
  dclp_t_is(
    dclp_t_body_kind(dclp_t_cst(dp, "prog_obligation_1")),
    expected="Def",
  )
  let cb = dclp_t_cst(dp, "prog")
  dclp_t_is(dclp_t_body_kind(cb), expected="Def")
  dclp_t_is(@kernel.eq_constr(cb.const_type, dclp_t_id_type()), expected="true")
  // No more obligations
  let msg = try {
    let _ = @vernac.Obls::next_obligation(pm~, None, None)
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  dclp_t_is(msg, expected="No obligations remaining")
}

///|
test "declare obls: Solve Obligations with a tactic" {
  let dp = dclp_t_fresh("DclpH")
  let pm = dclp_t_add_program("prog2")
  let pm = @vernac.Obls::solve_obligations(
    pm~,
    Some("prog2"),
    Some(dclp_t_tac()),
  )
  dclp_t_is(dclp_t_view(pm), expected="")
  dclp_t_is(dclp_t_body_kind(dclp_t_cst(dp, "prog2")), expected="Def")
}

///|
test "declare obls: Admit Obligations, errors on obligation numbers" {
  let dp = dclp_t_fresh("DclpI")
  let pm = dclp_t_add_program("prog3")
  let msg = try {
    let _ = @vernac.Obls::obligation((2, Some("prog3")), pm~, None)
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  dclp_t_is(msg, expected="Unknown obligation number 2")
  let msg = try {
    @vernac.Obls::check_solved_obligations(pm~, what_for=@lib.str("Section S"))
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  // As upstream, [Obls.check_solved_obligations] lists the programs for
  // which its [is_empty] (= "has an open obligation") is false.
  dclp_t_is(
    msg,
    expected="Unsolved obligations when closing Section S:  have unsolved obligations.",
  )
  let pm = @vernac.Obls::admit_obligations(pm~, None)
  dclp_t_is(dclp_t_view(pm), expected="")
  dclp_t_is(
    dclp_t_body_kind(dclp_t_cst(dp, "prog3_obligation_1")),
    expected="Undef",
  )
  dclp_t_is(dclp_t_body_kind(dclp_t_cst(dp, "prog3")), expected="Def")
  let msg = try {
    let _ = @vernac.Obls::show_term(pm~, Some("prog3"))
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  dclp_t_is(msg, expected="No obligations remaining")
}

///|
/// [inspect] (the package defines its own [inspect], [Prettyp.inspect]).
fn dclp_t_is(x : &Show, expected~ : String) -> Unit raise {
  assert_eq(x.to_string(), expected)
}

///|
/// A fresh library, with an empty table of opaque proofs (the opaque
/// handles of the new safe environment start again from 0).
fn dclp_t_fresh(name : String) -> @kernel.DirPath raise {
  let dp = dunv_t_fresh(name)
  @vernac.OpaquesSummary::init()
  dp
}

///|
test "declare proof: start_definition introduces the named binders" {
  let dp = dclp_t_fresh("DclpJ")
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let cinfo = @vernac.CInfo::make(
    name="with_args",
    typ=dclp_t_id_type(),
    args=@list.List([Name("Q"), Name("q")]),
  )
  let lemma = @vernac.DeclareProof::start_definition(
    info=@vernac.DeclareInfo::make(kind=IsProof(Lemma)),
    cinfo~,
    sigma,
  )
  let lemma = @vernac.DeclareProof::finish_late_init(lemma, Explicit(None))
  dclp_t_is(
    @vernac.DeclareProof::has_late_init(lemma) is Some(Explicit(None)),
    expected="true",
  )
  dclp_t_is(
    @vernac.DeclareProof::get_used_variables(lemma) is None,
    expected="true",
  )
  let (_, genv) = @vernac.DeclareProof::get_goal_context(lemma, 1)
  // As upstream, [auto_intros_tac] takes the names in reverse order (the
  // first binder is named by the last name)
  dclp_t_is(
    genv.named_context().map(d => d.id()).to_array().join(","),
    expected="Q,q",
  )
  let lemma = @vernac.DeclareProof::compact(lemma)
  let lemma = @vernac.DeclareProof::by(
      @library.Global::env(),
      @tactics.assumption(),
      lemma,
    ).0
  let _ = @vernac.DeclareProof::save_regular(
    proof=lemma,
    opaque_=Transparent,
    idopt=None,
  )
  dclp_t_is(dclp_t_body_kind(dclp_t_cst(dp, "with_args")), expected="Def")
}

///|
test "declare obls: Obligations and Preterm" {
  let _ = dclp_t_fresh("DclpK")
  let pm = dclp_t_add_program("prog4")
  @vernac.Obls::show_obligations(pm~, None)
  let pp = @vernac.Obls::show_term(pm~, None)
  let env = @library.Global::env()
  let ptyp = @printing.pr_constr_env(
    env,
    @engine.EvarMap::from_env(env),
    dclp_t_id_type(),
  )
  dclp_t_is(
    @lib.string_of_ppcmds(pp),
    expected="prog4 : " +
      @lib.string_of_ppcmds(ptyp) +
      " :=\nprog4_obligation_1",
  )
  let msg = try {
    @vernac.Obls::show_obligations(pm~, Some("other"))
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  dclp_t_is(msg, expected="No obligations for program other")
}
