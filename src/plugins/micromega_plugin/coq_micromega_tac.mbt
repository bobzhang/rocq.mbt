// Port of src/coq_micromega.ml of the rocq-micromega-plugin package
// (end; a copy of src/plugins/micromega/coq_micromega_tac.mbt, with the
// tactics renamed as upstream: [xlra_Q] is [mp_lra_Q], [wlia] is
// [mp_wlia], ...): the provers and their
// persistent caches, the pruning of the proofs, and the tactics. See
// coq_micromega.mbt for the deviations; specific to this part:
// - CSDP: Rocq cannot spawn processes here. [require_csdp] always raises
//   [CsdpNotFound] ([System.is_in_system_path "csdp"] cannot be checked),
//   so the tactics using the external prover (sos, psatz) fail with
//   upstream's documented message ([fail_csdp_not_found]) unless the
//   answer is in the cache file ".csdp.cache" (looked up first, as
//   upstream, through [xcall_csdpcert]).
// - [MakeCache (T)] is [mm_memo_opt], parameterised by the equality and
//   hash functions of [T]; [Hashtbl.hash] on the integer prover options is
//   the identity (the hash is only used inside the cache files, whose
//   format differs from upstream's anyway, see persistent_cache.mbt).
// - The [prover] record is [McProver]; its [pp_prf] is only used by debug
//   outputs.
// - [micromega_tauto]'s handler of [Not_found] does not print the OCaml
//   backtrace.

///|
/// [('option, 'a, 'prf, 'model) prover]
priv struct McProver[O, C, P, M] {
  /// find the options of the prover
  get_option : () -> O
  /// the prover itself
  prover : (O, @list.List[@micromega_core.NFormula[C]]) -> CertificateRes[P, M] raise
  /// extract the indexes of the hypotheses really used in the proof
  hyps : (P) -> @sorted_set.SortedSet[Int32]
  /// remap the hyp indexes according to function
  compact : (P, (Int32) -> Int32 raise) -> P raise
  /// pretty printing of proof
  pp_prf : (StringBuilder, P) -> Unit
}

///|
/// [find_witness p polys1]
fn[O, C, P, M] find_witness(
  p : McProver[O, C, P, M],
  polys1 : McClause[C],
) -> CertificateRes[P, M] raise {
  let polys1 = polys1.map(x => x.0)
  (p.prover)((p.get_option)(), polys1)
}

///|
/// [witness_list prover l]: a proof for each of the clauses.
fn[O, C, P, M] witness_list(
  prover : McProver[O, C, P, M],
  l : McCnf[C],
) -> CertificateRes[@list.List[P], (M, McClause[C])] raise {
  let mut stack = l.rev()
  let mut acc = @list.List([])
  while true {
    match stack {
      Empty => return Prf(acc)
      More(e, tail=rest) => {
        stack = rest
        match find_witness(prover, e) {
          Model(m) => return Model((m, e))
          Unknown => return Unknown
          Prf(w) => acc = acc.prepend(w)
        }
      }
    }
  }
  Unknown
}

///|
/// [CList.equal]
fn[A] mm_list_equal(
  eq : (A, A) -> Bool,
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> Bool {
  match (l1, l2) {
    (Empty, Empty) => true
    (More(x, tail=l1), More(y, tail=l2)) =>
      eq(x, y) && mm_list_equal(eq, l1, l2)
    _ => false
  }
}

///|
/// [List.nth l i] ([Failure "nth"] / [Invalid_argument "List.nth"]).
fn[A] mm_nth(l : @list.List[A], i : Int32) -> A raise {
  if i < 0 {
    raise @clib.InvalidArgument("List.nth")
  }
  match l.nth(i) {
    Some(x) => x
    None => raise Failure("nth")
  }
}

///|
/// [List.fold_left2] ([Invalid_argument "List.fold_left2"] on lists of
/// different lengths).
fn[A, B, Acc] mm_fold_left2(
  f : (Acc, A, B) -> Acc raise,
  init : Acc,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> Acc raise {
  let mut acc = init
  let mut l1 = l1
  let mut l2 = l2
  while true {
    match (l1, l2) {
      (Empty, Empty) => return acc
      (More(a, tail=r1), More(b, tail=r2)) => {
        acc = f(acc, a, b)
        l1 = r1
        l2 = r2
      }
      _ => raise @clib.InvalidArgument("List.fold_left2")
    }
  }
  acc
}

///|
/// [eq_formula] (local to [compact_proofs])
fn[C] mm_eq_formula(
  eq_cst : (C, C) -> Bool,
  x : @micromega_core.NFormula[C],
  y : @micromega_core.NFormula[C],
) -> Bool {
  @micromega_core.McHash::eq_pol(eq_cst, x.0, y.0) &&
  @micromega_core.McHash::eq_op1(x.1, y.1)
}

///|
/// [compact_proof old_cl prf new_cl] (local to [compact_proofs])
fn[O, C, P, M] compact_proof(
  prover : McProver[O, C, P, M],
  eq_cst : (C, C) -> Bool,
  old_cl : McClause[C],
  prf : P,
  new_cl : McClause[C],
) -> P raise {
  let new_cl = @list.List(new_cl.to_array().mapi((i, x) => (x.0, i)))
  let remap = (i : Int32) => {
    let formula = mm_nth(old_cl, i).0 catch {
        Failure(_) => raise Failure("bad old index")
        e => raise e
      }
    // [CList.assoc_f eq_formula formula new_cl]
    for p in new_cl {
      if mm_eq_formula(eq_cst, formula, p.0) {
        return p.1
      }
    }
    raise @clib.NotFound
  }
  let res = (prover.compact)(prf, remap) catch {
    x if @lib.CErrors::noncritical(x) => {
      if debug {
        println("Proof compaction \{x}")
      }
      // This should not happen -- this is the recovery plan...
      match (prover.prover)((prover.get_option)(), new_cl.map(x => x.0)) {
        Unknown | Model(_) => raise Failure("proof compaction error")
        Prf(p) => p
      }
    }
    x => raise x
  }
  if debug {
    let o = StringBuilder()
    (prover.pp_prf)(o, res)
    println(" -> \{o.to_string()}")
  }
  res
}

///|
/// [compact_proofs prover eq_cst cnf_ff res cnf_ff']: prune the proof
/// objects, according to the 'diff' between two cnf formulas.
fn[O, C, P, M] compact_proofs(
  prover : McProver[O, C, P, M],
  eq_cst : (C, C) -> Bool,
  cnf_ff : McCnf[C],
  res : @list.List[P],
  cnf_ffp : McCnf[C],
) -> @list.List[P] raise {
  let is_proof_compatible = (
    hcp : (McClause[C], McClause[C], P),
    new_cl : McClause[C],
  ) => {
    let (hyps, _, _) = hcp
    // We do not have to compare [e1] with [e2] because [t1 = t2] ensures
    // by uid generation that they must be the same
    @micromega_core.is_sublist(
      (
        x : (@micromega_core.NFormula[C], (Int32, @kernel.Constr)),
        y : (@micromega_core.NFormula[C], (Int32, @kernel.Constr)),
      ) => {
        @micromega_core.Tag::compare(x.1.0, y.1.0) == 0 &&
        mm_eq_formula(eq_cst, x.0, y.0)
      },
      hyps,
      new_cl,
    )
  }
  let cnf_res = mm_fold_left2(
    (acc : @list.List[(McClause[C], McClause[C], P)], cl, prf) => {
      let hyps = selecti((prover.hyps)(prf), cl)
      acc.prepend((hyps, cl, prf))
    },
    @list.List([]),
    cnf_ff,
    res,
  ).rev()
  // we get pairs clause * proof
  if debug {
    println("CNFRES")
    let o = StringBuilder()
    pp_cnf_tag(o, cnf_ff)
    println("CNFOLD \{o.to_string()}")
    for x in cnf_res {
      let (hyps, cl, _) = x
      let o = StringBuilder()
      pp_clause_tag(o, cl)
      o.write_string(" -> ")
      pp_clause_tag(o, hyps)
      println("\nProver \{o.to_string()}")
    }
    let o = StringBuilder()
    pp_cnf_tag(o, cnf_ffp)
    println("CNFNEW \{o.to_string()}")
  }
  let out = []
  for x in cnf_ffp {
    let found = cnf_res.find(p => is_proof_compatible(p, x))
    match found {
      None => {
        println("ERROR: no compatible proof")
        raise Failure("Cannot find compatible proof")
      }
      Some((_, o, p)) => out.push(compact_proof(prover, eq_cst, o, p, x))
    }
  }
  @list.List(out)
}

///|
/// [abstract_formula hyps f]: "hide out" tagged atoms of a formula by
/// transforming them into generic variables.
fn[C] abstract_formula(
  hyps : @micromega_core.TagSet,
  f : McFormula[C],
) -> McFormula[C] raise {
  // the record fields are evaluated right to left
  let c_eq = rocq_eq()
  let c_not = rocq_not()
  let c_negb = rocq_negb()
  let c_iff = rocq_iff()
  let c_eqb = rocq_eqb()
  let c_or = rocq_or()
  let c_orb = rocq_orb()
  let c_and = rocq_and()
  let c_andb = rocq_andb()
  let c_False = rocq_False()
  let c_false = rocq_false()
  let c_True = rocq_True()
  let c_true = rocq_true()
  // the closures of [to_constr] cannot raise: the first error is re-raised
  // after [Mc.abst_form]
  let err : Ref[Error?] = Ref(None)
  let guarded = (f : () -> @kernel.Constr raise) => {
    f() catch {
      e => {
        if err.val is None {
          err.val = Some(e)
        }
        @engine.mk_rel(1)
      }
    }
  }
  let to_constr : @micromega_core.ToConstrT[
    @micromega_core.Formula[C],
    (Int32, @kernel.Constr),
    @kernel.Constr,
  ] = {
    mkTT: k => {
      match k {
        IsProp => c_True
        IsBool => c_true
      }
    },
    mkFF: k => {
      match k {
        IsProp => c_False
        IsBool => c_false
      }
    },
    mkA: (_, _, tgt) => tgt.1,
    mkAND: (k, x, y) => {
      @kernel.mk_app(
        match k {
          IsProp => c_and
          IsBool => c_andb
        },
        [x, y],
      )
    },
    mkOR: (k, x, y) => {
      @kernel.mk_app(
        match k {
          IsProp => c_or
          IsBool => c_orb
        },
        [x, y],
      )
    },
    mkIMPL: (k, x, y) => {
      match k {
        IsProp => @engine.mk_arrow(x, @engine.ERelevance::relevant(), y)
        IsBool => guarded(() => mm_app(rocq_implb, [x, y]))
      }
    },
    mkIFF: (k, x, y) => {
      @kernel.mk_app(
        match k {
          IsProp => c_iff
          IsBool => c_eqb
        },
        [x, y],
      )
    },
    mkNOT: (k, x) => {
      @kernel.mk_app(
        match k {
          IsProp => c_not
          IsBool => c_negb
        },
        [x],
      )
    },
    mkEQ: (x, y) => guarded(() => @kernel.mk_app(c_eq, [rocq_bool(), x, y])),
  }
  let res = @micromega_core.abst_form(
    to_constr,
    tgt => hyps.contains(tgt.0),
    true,
    IsProp,
    f,
  )
  if err.val is Some(e) {
    raise e
  }
  res
}

///|
/// [abstract_wrt_formula f1 f2]: used in contexts where [f1] is already an
/// abstraction of [f2].
fn[C, D] abstract_wrt_formula(
  f1 : McFormula[C],
  f2 : McFormula[D],
) -> McFormula[D] raise {
  match (f1, f2) {
    (X(b, c), _) => X(b, c)
    (A(_), A(_)) => f2
    (AND(b, f1, f2), AND(_, f1p, f2p)) =>
      AND(b, abstract_wrt_formula(f1, f1p), abstract_wrt_formula(f2, f2p))
    (OR(b, f1, f2), OR(_, f1p, f2p)) =>
      OR(b, abstract_wrt_formula(f1, f1p), abstract_wrt_formula(f2, f2p))
    (IMPL(b, f1, _, f2), IMPL(_, f1p, x, f2p)) =>
      IMPL(b, abstract_wrt_formula(f1, f1p), x, abstract_wrt_formula(f2, f2p))
    (IFF(b, f1, f2), IFF(_, f1p, f2p)) =>
      IFF(b, abstract_wrt_formula(f1, f1p), abstract_wrt_formula(f2, f2p))
    (EQ(f1, f2), EQ(f1p, f2p)) =>
      EQ(abstract_wrt_formula(f1, f1p), abstract_wrt_formula(f2, f2p))
    (FF(b), FF(_)) => FF(b)
    (TT(b), TT(_)) => TT(b)
    (NOT(b, x), NOT(_, y)) => NOT(b, abstract_wrt_formula(x, y))
    _ => raise Failure("abstract_wrt_formula")
  }
}

///|
/// [exception CsdpNotFound]: raised by [really_call_csdpcert] if Rocq
/// didn't find a CSDP executable.
priv suberror CsdpNotFound

///|
fn is_csdp_not_found(e : Error) -> Bool {
  @lib.Loc::strip(e) is CsdpNotFound
}

///|
/// [fail_csdp_not_found ()]
fn fail_csdp_not_found() -> @engine.Tactic[Unit] {
  let s = "Skipping the rest of this tactic: the complexity of the goal requires the use of an external tool called CSDP. \n\n" +
    "However, the \"csdp\" binary is not present in the search path. \n\n" +
    "Some OS distributions include CSDP (package \"coinor-csdp\" on Debian for instance). You can download binaries and source code from <https://github.com/coin-or/csdp>."
  @tactics.tcl_fail(@lib.str(s))
}

///|
/// [formula_hyps_concl hyps concl]
fn[C] formula_hyps_concl(
  hyps : @list.List[(String, McFormula[C])],
  concl : McFormula[C],
) -> (McFormula[C], @list.List[String]) {
  hyps
  .to_array()
  .rev_fold(init=(concl, @list.List([])), (acc, idf) => {
    let (cc, ids) = acc
    let (id, f) = idf
    match f {
      X(_) => (cc, ids)
      _ => (IMPL(IsProp, f, Some(id), cc), ids.prepend(id))
    }
  })
}

///|
/// [fold_trace f accu tr]
fn[A, B] fold_trace(
  f : (B, A) -> B,
  accu : B,
  tr : @micromega_core.Trace[A],
) -> B {
  match tr {
    Null => accu
    Push(x, t) => fold_trace(f, f(accu, x), t)
    Merge(Null, t2) => fold_trace(f, accu, t2)
    Merge(Push(x, t1), t2) => fold_trace(f, f(accu, x), Merge(t1, t2))
    Merge(Merge(t1, t2), t3) => fold_trace(f, accu, Merge(t1, Merge(t2, t3)))
  }
}

///|
/// The result of [micromega_tauto].
type TautoRes[C, M] = CertificateRes[
  (@list.List[String], McFormula[C], @kernel.Constr),
  (M, McClause[C]),
]

///|
/// [micromega_tauto ?abstract pre_process cnf spec prover polys1 polys2]
/// (the inner function)
fn[O, C, P, M] micromega_tauto_aux(
  abstract_ : Bool,
  pre_process : (@micromega_core.Positive, McFormula[C]) -> McFormula[C],
  cnf : (@micromega_core.Kind, McFormula[C]) -> (
    McCnf[C],
    @micromega_core.Trace[(Int32, @kernel.Constr)],
  ),
  spec : DomainSpec[C, P],
  prover : McProver[O, C, P, M],
  polys1 : @list.List[(String, McFormula[C])],
  polys2 : McFormula[C],
) -> TautoRes[C, M] raise {
  // Express the goal as one big implication
  let (ff, _) = formula_hyps_concl(polys1, polys2)
  let mt = @micromega_core.CamlToCoq::positive(max_tag(ff))
  // Construction of cnf
  let pre_ff = pre_process(mt, ff)
  let (cnf_ff, cnf_ff_tags) = cnf(IsProp, pre_ff)
  match witness_list(prover, cnf_ff) {
    Model(m) => Model(m)
    Unknown => Unknown
    Prf(res) => {
      let deps = mm_fold_left2(
        (s : @micromega_core.TagSet, cl : McClause[C], prf) => {
          let mut tags : @micromega_core.TagSet = @sorted_set.SortedSet::empty()
          for i in (prover.hyps)(prf) {
            let t = mm_nth(cl, i).1.0
            if debug {
              println("T : \{i} -> \{t}")
            }
            tags = tags.insert(t)
          }
          s.union(tags)
        },
        fold_trace(
          (s : @micromega_core.TagSet, it : (Int32, @kernel.Constr)) => {
            s.insert(it.0)
          },
          @sorted_set.SortedSet::empty(),
          cnf_ff_tags,
        ),
        cnf_ff,
        res,
      )
      let ffp = if abstract_ { abstract_formula(deps, ff) } else { ff }
      let pre_ffp = pre_process(mt, ffp)
      let (cnf_ffp, _) = cnf(IsProp, pre_ffp)
      if debug {
        let pf = (f : McFormula[C]) => {
          let o = StringBuilder()
          pp_formula(o, f)
          o.to_string()
        }
        let pc = (f : McCnf[C]) => {
          let o = StringBuilder()
          pp_cnf_tag(o, f)
          o.to_string()
        }
        println("")
        println("TForm    : \{pf(ff)}")
        println("CNF    : \{pc(cnf_ff)}")
        println("TFormAbs : \{pf(ffp)}")
        println("TFormPre : \{pf(pre_ff)}")
        println("TFormPreAbs : \{pf(pre_ffp)}")
        println("CNF    : \{pc(cnf_ffp)}")
      }
      // Even if it does not work, this does not mean it is not provable
      // -- the prover is REALLY incomplete
      let resp = compact_proofs(prover, spec.coeff_eq, cnf_ff, res, cnf_ffp)
      let ids = @micromega_core.ids_of_formula(IsProp, ffp)
      let resp = dump_list(spec.proof_typ, spec.dump_proof, resp)
      if (show_used_hyps.get)() {
        @lib.Feedback::msg_info(
          @lib.str("Micromega used hypotheses: ") +
          @lib.pr_enum(id => @lib.str(id), ids),
        )
      }
      Prf((ids, ffp, resp))
    }
  }
}

///|
/// [micromega_tauto ?abstract pre_process cnf spec prover polys1 polys2]
fn[O, C, P, M] micromega_tauto(
  abstract_~ : Bool = true,
  pre_process : (@micromega_core.Positive, McFormula[C]) -> McFormula[C],
  cnf : (@micromega_core.Kind, McFormula[C]) -> (
    McCnf[C],
    @micromega_core.Trace[(Int32, @kernel.Constr)],
  ),
  spec : DomainSpec[C, P],
  prover : McProver[O, C, P, M],
  polys1 : @list.List[(String, McFormula[C])],
  polys2 : McFormula[C],
) -> TautoRes[C, M] raise {
  micromega_tauto_aux(abstract_, pre_process, cnf, spec, prover, polys1, polys2) catch {
    e if @lib.Loc::strip(e) is @clib.NotFound => Unknown
    e => raise e
  }
}

///|
/// [fresh_id avoid id gl]
fn fresh_id(
  avoid : @sorted_set.SortedSet[String],
  id : String,
  gl : @engine.Goal,
) -> String {
  @tactics.fresh_id_in_env(avoid, id, gl.env())
}

///|
/// [clear_all_no_check]
fn clear_all_no_check() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let concl = gl.concl()
    let env = env.reset_with_named_context(@kernel.empty_named_context_val)
    @proofs.refine_with_principal(typecheck=false, sigma => {
      let (sigma, ev) = @engine.new_evar(env, sigma, concl)
      (sigma, ev, Some(@engine.dest_evar(sigma, ev).0))
    })
  })
}

///|
/// [List.map (fun (id, _) -> Tactics.introduction id) l] as a
/// [tclTHENLIST]
fn[A] mm_intros(l : @list.List[(String, A)]) -> @engine.Tactic[Unit] {
  @tactics.tcl_thenlist(l.map(p => @tactics.introduction(p.0)))
}

///|
/// [micromega_gen parse_arith pre_process cnf spec dumpexpr prover tac]
/// (the inner function)
fn[O, C, P, M] micromega_gen_aux(
  parse_arith : (@micromega_core.Kind, McEnv, @kernel.Constr, McGl) -> (
    @micromega_core.Formula[C],
    McEnv,
  ) raise,
  pre_process : (@micromega_core.Positive, McFormula[C]) -> McFormula[C],
  cnf : (@micromega_core.Kind, McFormula[C]) -> (
    McCnf[C],
    @micromega_core.Trace[(Int32, @kernel.Constr)],
  ),
  spec : () -> DomainSpec[C, P] raise,
  dumpexpr : () -> DumpExpr[C] raise,
  prover : McProver[O, C, P, M],
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let genv = gl.env()
    let concl = gl.concl()
    let mgl : McGl = { env: genv, sigma, }
    let r = try {
      let (hyps, concl, env) = parse_goal(
        mgl,
        parse_arith,
        McEnv::empty(mgl),
        @engine.named_context(genv),
        concl,
      )
      let env = McEnv::elements(env)
      let spec = spec()
      let dumpexpr = dumpexpr()
      if debug {
        @lib.Feedback::msg_debug(@lib.str("Env ") + McEnv::pp(mgl, env))
      }
      match micromega_tauto(pre_process, cnf, spec, prover, hyps, concl) {
        Unknown => @tactics.tcl_fail(@lib.str(" Cannot find witness"))
        Model(_) => @tactics.tcl_fail(@lib.str(" Cannot find witness"))
        Prf((ids, ffp, resp)) => {
          let (arith_goal, props, vars, ff_arith) = make_goal_of_formula(
            mgl, dumpexpr, ffp,
          )
          let intro_vars = mm_intros(vars)
          let intro_props = mm_intros(props)
          let goal_name = fresh_id(
            @sorted_set.SortedSet::empty(),
            "__arith",
            gl,
          )
          let envp = vars.map(p => (@engine.mk_var(p.0), p.1))
          let cert_typ = mm_app(rocq_list, [spec.proof_typ])
          let tac_arith = @tactics.tcl_thenlist(
            @list.List([
              clear_all_no_check(),
              intro_props,
              intro_vars,
              micromega_order_change(spec, resp, cert_typ, envp, ff_arith),
            ]),
          )
          let goal_props = McEnv::elements(prop_env_of_formula(mgl, ffp))
            .map(p => p.0)
            .rev()
          let goal_vars = {
            let a = []
            for p in vars {
              a.push(mm_nth(env, p.1 - 1).0)
            }
            @list.List(a)
          }
          let arith_args = goal_props.concat(goal_vars)
          let kill_arith = @tactics.tcl_then(tac_arith, tac)
          @tactics.tcl_then(
            @tactics.assert_by(Name(goal_name), arith_goal, kill_arith),
            @tactics.exact_check(
              @engine.applist(
                @engine.mk_var(goal_name),
                arith_args.concat(ids.map(@engine.mk_var)),
              ),
            ),
          )
        }
      }
    } catch {
      e if is_csdp_not_found(e) => fail_csdp_not_found()
      e => raise e
    }
    r
  })
}

///|
/// [micromega_wit_gen pre_process cnf spec prover wit_id ff]
fn[O, C, P, M] micromega_wit_gen(
  pre_process : (@micromega_core.Positive, McFormula[C]) -> McFormula[C],
  cnf : (@micromega_core.Kind, McFormula[C]) -> (
    McCnf[C],
    @micromega_core.Trace[(Int32, @kernel.Constr)],
  ),
  spec : () -> DomainSpec[C, P] raise,
  prover : McProver[O, C, P, M],
  wit_id : String,
  ff : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    try {
      let spec = spec()
      let undump_cstr = (sigma, c) => undump_cstr(spec.undump_coeff, sigma, c)
      let tg = (@micromega_core.Tag::from(0), rocq_tt())
      let ff = undump_formula(undump_cstr, tg, sigma, ff)
      match
        micromega_tauto(
          abstract_=false,
          pre_process,
          cnf,
          spec,
          prover,
          @list.List([]),
          ff,
        ) {
        Unknown => @tactics.tcl_fail(@lib.str(" Cannot find witness"))
        Model(_) => @tactics.tcl_fail(@lib.str(" Cannot find witness"))
        Prf((_, _, resp)) => {
          let tresp = mm_app(rocq_list, [spec.proof_typ])
          @tactics.letin_tac(
            None,
            Name(wit_id),
            resp,
            Some(tresp),
            @pretyping.nowhere(),
          )
        }
      }
    } catch {
      e if is_csdp_not_found(e) => fail_csdp_not_found()
      e => raise e
    }
  })
}

///|
/// [micromega_order_changer cert env ff]
fn micromega_order_changer(
  cert : @kernel.Constr,
  env : @list.List[(@kernel.Constr, Int32)],
  ff : McFormula[@micromega_core.Rcst],
) -> @engine.Tactic[Unit] raise {
  let coeff = rocq_Rcst()
  let dump_coeff = dump_rcst
  let typ = rocq_R()
  let cert_typ = {
    let w = rocq_QWitness()
    mm_app(rocq_list, [w])
  }
  let formula_typ = mm_app(rocq_Cstr, [coeff])
  let ff = dump_formula(formula_typ, f => dump_cstr(coeff, dump_coeff, f), ff)
  let vm = dump_varmap(typ, vm_of_list(env))
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let concl = gl.concl()
    let wit = ("__wit", cert, cert_typ)
    let varmap = ("__varmap", vm, mm_app(rocq_VarMap, [typ]))
    let ip = rocq_IsProp()
    let fft = ("__ff", ff, mm_app(rocq_Formula, [formula_typ, ip]))
    @tactics.tcl_thenlist(
      @list.List([
        @tactics.change_concl(set(sigma, @list.List([fft, varmap, wit]), concl)),
      ]),
    )
  })
}

///|
/// [micromega_genr prover tac] (the inner function)
fn[O, M] micromega_genr_aux(
  prover : McProver[
    O,
    @micromega_core.Q,
    @micromega_core.Psatz[@micromega_core.Q],
    M,
  ],
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  let parse_arith = parse_rarith
  let spec = () => {
    let proof_typ = rocq_QWitness()
    let coeff = rocq_Rcst()
    let typ = rocq_R()
    let spec : DomainSpec[
      @micromega_core.Q,
      @micromega_core.Psatz[@micromega_core.Q],
    ] = {
      typ,
      coeff,
      dump_coeff: dump_q,
      undump_coeff: parse_q,
      proof_typ,
      dump_proof: p => dump_psatz(rocq_Q, dump_q, p),
      coeff_eq: @micromega_core.qeq_bool,
    }
    spec
  }
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let genv = gl.env()
    let concl = gl.concl()
    let mgl : McGl = { env: genv, sigma, }
    try {
      let (hyps, concl, env) = parse_goal(
        mgl,
        parse_arith,
        McEnv::empty(mgl),
        @engine.named_context(genv),
        concl,
      )
      let env = McEnv::elements(env)
      let spec = spec()
      let to_q = (f : McFormula[@micromega_core.Rcst]) => {
        @micromega_core.map_bformula(
          IsProp,
          a => @micromega_core.map_formula(@micromega_core.q_of_rcst, a),
          f,
        )
      }
      let hypsp = hyps.map(p => (p.0, to_q(p.1)))
      let conclp = to_q(concl)
      match
        micromega_tauto(
          (_, x) => x,
          (k, f) => @micromega_core.cnf_q(k, f),
          spec,
          prover,
          hypsp,
          conclp,
        ) {
        Unknown | Model(_) =>
          @tactics.tcl_fail(@lib.str(" Cannot find witness"))
        Prf((ids, ffp, resp)) => {
          let (ff, ids) = formula_hyps_concl(
            hyps.filter(p => ids.contains(p.0)),
            concl,
          )
          let ffp = abstract_wrt_formula(ffp, ff)
          let (arith_goal, props, vars, ff_arith) = make_goal_of_formula(
            mgl,
            dump_rexpr(),
            ffp,
          )
          let intro_vars = mm_intros(vars)
          let intro_props = mm_intros(props)
          let ipat_of_name = (id : String) => {
            Some(
              @lib.CAst::make(
                @proofs.IntroPatternExpr::IntroNaming(IntroIdentifier(id)),
              ),
            )
          }
          let goal_name = fresh_id(
            @sorted_set.SortedSet::empty(),
            "__arith",
            gl,
          )
          let envp = vars.map(p => (@engine.mk_var(p.0), p.1))
          let tac_arith = @tactics.tcl_thenlist(
            @list.List([
              clear_all_no_check(),
              intro_props,
              intro_vars,
              micromega_order_changer(resp, envp, ff_arith),
            ]),
          )
          let goal_props = McEnv::elements(prop_env_of_formula(mgl, ffp))
            .map(p => p.0)
            .rev()
          let goal_vars = {
            let a = []
            for p in vars {
              a.push(mm_nth(env, p.1 - 1).0)
            }
            @list.List(a)
          }
          let arith_args = goal_props.concat(goal_vars)
          let kill_arith = @tactics.tcl_then(tac_arith, tac)
          @tactics.tcl_thens(
            @tactics.forward(
              true,
              Some(None),
              ipat_of_name(goal_name),
              arith_goal,
            ),
            @list.List([
              kill_arith,
              @tactics.tcl_thenlist(
                @list.List([
                  @tactics.generalize(ids.map(@engine.mk_var)),
                  @tactics.exact_check(
                    @engine.applist(@engine.mk_var(goal_name), arith_args),
                  ),
                ]),
              ),
            ]),
          )
        }
      }
    } catch {
      e if is_csdp_not_found(e) => fail_csdp_not_found()
      e => raise e
    }
  })
}

///|
/// [lift_ratproof prover l]
fn[M, N] lift_ratproof(
  prover : (@list.List[@micromega_core.NFormula[@micromega_core.Z]]) -> CertificateRes[
    @micromega_core.Psatz[@micromega_core.Z],
    M,
  ] raise,
  l : @list.List[@micromega_core.NFormula[@micromega_core.Z]],
) -> CertificateRes[@micromega_core.ZArithProof, N] raise {
  match prover(l) {
    Unknown | Model(_) => Unknown
    Prf(c) => Prf(RatProof(c, DoneProof))
  }
}

///|
/// [micromega_polys]
type MicromegaPolys = @micromega_core.MicromegaPolys

///|
/// [provername]
type ProverName = @micromega_core.ProverName

///|
/// [MakeCache (T)].memo_opt use_cache cache_file f
fn[O : @clib.VoCodec, C : @clib.VoCodec, V : @clib.VoCodec] mm_memo_opt(
  hash_prover_option : (Int32, O) -> Int32,
  hash_coeff : (Int32, C) -> Int32,
  eq_prover_option : (O, O) -> Bool,
  eq_coeff : (C, C) -> Bool,
  use_cache : () -> Bool,
  cache_file : String,
  f : ((O, @list.List[(@micromega_core.Pol[C], @micromega_core.Op1)])) -> V raise,
) -> ((O, @list.List[(@micromega_core.Pol[C], @micromega_core.Op1)])) -> V raise {
  let equal = (
    x : (O, @list.List[(@micromega_core.Pol[C], @micromega_core.Op1)]),
    y : (O, @list.List[(@micromega_core.Pol[C], @micromega_core.Op1)]),
  ) => {
    @micromega_core.McHash::eq_pair(
      eq_prover_option,
      (l1, l2) => {
        mm_list_equal(
          (a, b) => {
            @micromega_core.McHash::eq_pair(
              (p1, p2) => @micromega_core.McHash::eq_pol(eq_coeff, p1, p2),
              @micromega_core.McHash::eq_op1,
              a,
              b,
            )
          },
          l1,
          l2,
        )
      },
      x,
      y,
    )
  }
  let hash_cstr = (h : Int32, c : (@micromega_core.Pol[C], @micromega_core.Op1)) => {
    @micromega_core.McHash::hash_pair(
      (h, p) => @micromega_core.McHash::hash_pol(hash_coeff, h, p),
      @micromega_core.McHash::hash_op1,
      h,
      c,
    )
  }
  let hash = (
    x : (O, @list.List[(@micromega_core.Pol[C], @micromega_core.Op1)]),
  ) => {
    @micromega_core.McHash::hash_pair(
      hash_prover_option,
      (h, l : @list.List[(@micromega_core.Pol[C], @micromega_core.Op1)]) => {
        l.fold(init=h, hash_cstr)
      },
      0,
      x,
    )
  }
  let memof = PHashtable::memo(cache_file, { equal, hash, }, f)
  x => if use_cache() { memof(x) } else { f(x) }
}

///|
/// [require_csdp ()]: [System.is_in_system_path "csdp"] cannot be checked
/// (no process can be spawned): CSDP is never found.
fn require_csdp() -> Unit raise {
  raise CsdpNotFound
}

///|
/// [really_call_csdpcert provername poly]
fn really_call_csdpcert(
  provername : ProverName,
  poly : MicromegaPolys,
) -> @micromega_core.Positivstellensatz? raise {
  require_csdp()
  let cmdname = "csdpcert"
  let r : @micromega_core.CsdpCertificate = @micromega_core.command(
    cmdname,
    [cmdname],
    (provername, poly),
  )
  match r {
    F(str) => {
      if debug {
        println("really_call_csdpcert : \{str}")
      }
      raise Failure(str)
    }
    S(res) => res
  }
}

///|
/// [xcall_csdpcert]: check the cache before calling the prover.
let xcall_csdpcert : ((ProverName, MicromegaPolys)) -> @micromega_core.Positivstellensatz? raise = mm_memo_opt(
  (h, o : ProverName) => {
    @micromega_core.McHash::hash_pair(
      @micromega_core.McHash::hash_string,
      (h, x : Int32?) => {
        @micromega_core.McHash::hash_elt(
          (o : Int32?) => {
            match o {
              None => 0
              Some(x) => x
            }
          },
          h,
          x,
        )
      },
      h,
      o,
    )
  },
  @micromega_core.McHash::hash_q,
  (a : ProverName, b : ProverName) => a.0 == b.0 && a.1 == b.1,
  @micromega_core.McHash::eq_q,
  use_csdp_cache,
  ".csdp.cache",
  pb => really_call_csdpcert(pb.0, pb.1),
)

///|
/// [call_csdpcert prover pb]
fn call_csdpcert(
  prover : ProverName,
  pb : MicromegaPolys,
) -> @micromega_core.Positivstellensatz? raise {
  xcall_csdpcert((prover, pb))
}

///|
/// [z_to_q_pol e]
fn z_to_q_pol(
  e : @micromega_core.Pol[@micromega_core.Z],
) -> @micromega_core.Pol[@micromega_core.Q] {
  match e {
    Pc(z) => Pc({ qnum: z, qden: XH, })
    Pinj(p, pol) => Pinj(p, z_to_q_pol(pol))
    PX(pol1, p, pol2) => PX(z_to_q_pol(pol1), p, z_to_q_pol(pol2))
  }
}

///|
/// [call_csdpcert_q provername poly]
fn[M] call_csdpcert_q(
  provername : ProverName,
  poly : MicromegaPolys,
) -> CertificateRes[@micromega_core.Psatz[@micromega_core.Q], M] raise {
  match call_csdpcert(provername, poly) {
    None => Unknown
    Some(cert) => {
      let cert = Certificate::q_cert_of_pos(cert)
      if @micromega_core.q_weak_checker(poly, cert) {
        Prf(cert)
      } else {
        println("buggy certificate")
        Unknown
      }
    }
  }
}

///|
/// [call_csdpcert_z provername poly]
fn[M] call_csdpcert_z(
  provername : ProverName,
  poly : @list.List[@micromega_core.NFormula[@micromega_core.Z]],
) -> CertificateRes[@micromega_core.Psatz[@micromega_core.Z], M] raise {
  let l = poly.map(p => (z_to_q_pol(p.0), p.1))
  match call_csdpcert(provername, l) {
    None => Unknown
    Some(cert) => {
      let cert = Certificate::z_cert_of_pos(cert)
      if @micromega_core.z_weak_checker(poly, cert) {
        Prf(cert)
      } else {
        println("buggy certificate")
        Unknown
      }
    }
  }
}

///|
/// [xhyps_of_cone base acc prf]
fn[C] xhyps_of_cone(
  base : Int32,
  acc : @sorted_set.SortedSet[Int32],
  prf : @micromega_core.Psatz[C],
) -> @sorted_set.SortedSet[Int32] {
  match prf {
    PsatzC(_) | PsatzZ | PsatzSquare(_) => acc
    PsatzIn(n) => {
      let n = @micromega_core.CoqToCaml::nat(n)
      if n >= base {
        acc.insert(n - base)
      } else {
        acc
      }
    }
    PsatzLet(e1, e2) =>
      xhyps_of_cone(base + 1, xhyps_of_cone(base, acc, e1), e2)
    PsatzMulC(_, c) => xhyps_of_cone(base, acc, c)
    PsatzAdd(e1, e2) | PsatzMulE(e1, e2) =>
      xhyps_of_cone(base, xhyps_of_cone(base, acc, e2), e1)
  }
}

///|
/// [hyps_of_cone prf]
fn[C] hyps_of_cone(
  prf : @micromega_core.Psatz[C],
) -> @sorted_set.SortedSet[Int32] {
  xhyps_of_cone(0, @sorted_set.SortedSet::empty(), prf)
}

///|
/// [xhyps] (local to [hyps_of_pt])
fn xhyps_pt(
  base : Int32,
  pt : @micromega_core.ZArithProof,
  acc : @sorted_set.SortedSet[Int32],
) -> @sorted_set.SortedSet[Int32] {
  match pt {
    DoneProof => acc
    RatProof(c, pt) => xhyps_pt(base + 1, pt, xhyps_of_cone(base, acc, c))
    CutProof(c, pt) => xhyps_pt(base + 1, pt, xhyps_of_cone(base, acc, c))
    SplitProof(_, p1, p2) => xhyps_pt(base + 1, p1, xhyps_pt(base + 1, p2, acc))
    EnumProof(c1, c2, l) => {
      let s = xhyps_of_cone(base, xhyps_of_cone(base, acc, c2), c1)
      l.fold(init=s, (s, x) => xhyps_pt(base + 1, x, s))
    }
    ExProof(_, pt) => xhyps_pt(base + 3, pt, acc)
  }
}

///|
/// [hyps_of_pt pt]
fn hyps_of_pt(pt : @micromega_core.ZArithProof) -> @sorted_set.SortedSet[Int32] {
  xhyps_pt(0, pt, @sorted_set.SortedSet::empty())
}

///|
/// [compact_cone prf f]
fn[C] compact_cone(
  prf : @micromega_core.Psatz[C],
  f : (Int32) -> Int32 raise,
) -> @micromega_core.Psatz[C] raise {
  let translate = (ofset : Int32, x : Int32) => {
    if x < ofset {
      x
    } else {
      f(x - ofset) + ofset
    }
  }
  let np = (ofset : Int32, n : @micromega_core.Nat) => {
    @micromega_core.CamlToCoq::nat(
      translate(ofset, @micromega_core.CoqToCaml::nat(n)),
    )
  }
  fn xinterp(
    ofset : Int32,
    prf : @micromega_core.Psatz[C],
  ) -> @micromega_core.Psatz[C] raise {
    match prf {
      PsatzC(_) | PsatzZ | PsatzSquare(_) => prf
      PsatzIn(n) => PsatzIn(np(ofset, n))
      PsatzLet(e1, e2) => {
        // constructor arguments are evaluated right to left
        let b = xinterp(ofset + 1, e2)
        PsatzLet(xinterp(ofset, e1), b)
      }
      PsatzMulC(e, c) => PsatzMulC(e, xinterp(ofset, c))
      PsatzAdd(e1, e2) => {
        let b = xinterp(ofset, e2)
        PsatzAdd(xinterp(ofset, e1), b)
      }
      PsatzMulE(e1, e2) => {
        let b = xinterp(ofset, e2)
        PsatzMulE(xinterp(ofset, e1), b)
      }
    }
  }

  xinterp(0, prf)
}

///|
/// [compact_pt pt f]
fn compact_pt(
  pt : @micromega_core.ZArithProof,
  f : (Int32) -> Int32 raise,
) -> @micromega_core.ZArithProof raise {
  let translate = (ofset : Int32) => {
    (x : Int32) => if x < ofset { x } else { f(x - ofset) + ofset }
  }
  fn compact_pt_rec(
    ofset : Int32,
    pt : @micromega_core.ZArithProof,
  ) -> @micromega_core.ZArithProof raise {
    match pt {
      DoneProof => DoneProof
      RatProof(c, pt) => {
        let b = compact_pt_rec(ofset + 1, pt)
        RatProof(compact_cone(c, translate(ofset)), b)
      }
      CutProof(c, pt) => {
        let b = compact_pt_rec(ofset + 1, pt)
        CutProof(compact_cone(c, translate(ofset)), b)
      }
      SplitProof(p, p1, p2) => {
        let c = compact_pt_rec(ofset + 1, p2)
        SplitProof(p, compact_pt_rec(ofset + 1, p1), c)
      }
      EnumProof(c1, c2, l) => {
        let c = mm_map_rl(x => compact_pt_rec(ofset + 1, x), l)
        let b = compact_cone(c2, translate(ofset))
        EnumProof(compact_cone(c1, translate(ofset)), b, c)
      }
      ExProof(x, pt) => ExProof(x, compact_pt_rec(ofset + 3, pt))
    }
  }

  compact_pt_rec(0, pt)
}

///|
/// [Mc.map f l] for a raising [f] (the extracted [map] evaluates
/// [f a :: map f l] right to left: the tail first).
fn[A, B] mm_map_rl(
  f : (A) -> B raise,
  l : @list.List[A],
) -> @list.List[B] raise {
  match l {
    Empty => @list.List([])
    More(a, tail=l) => {
      let t = mm_map_rl(f, l)
      t.prepend(f(a))
    }
  }
}

///|
/// [lift_pexpr_prover p l]
fn[C, R] lift_pexpr_prover(
  p : (@list.List[(@micromega_core.PExpr[C], @micromega_core.Op1)]) -> R raise,
  l : @list.List[@micromega_core.NFormula[C]],
) -> R raise {
  p(l.map(eo => (@micromega_core.denorm(eo.0), eo.1)))
}

///|
/// [CacheZ.memo_opt]
fn cache_z_memo_opt(
  use_cache : () -> Bool,
  cache_file : String,
  f : ((Int32, @list.List[@micromega_core.NFormula[@micromega_core.Z]])) -> ZRes raise,
) -> ((Int32, @list.List[@micromega_core.NFormula[@micromega_core.Z]])) -> ZRes raise {
  mm_memo_opt(
    (h, o : Int32) => @micromega_core.McHash::hash_elt(x => x, h, o),
    @micromega_core.McHash::hash_z,
    (a : Int32, b : Int32) => a == b,
    @micromega_core.McHash::eq_z,
    use_cache,
    cache_file,
    f,
  )
}

///|
/// [CacheQ.memo_opt]
fn cache_q_memo_opt(
  use_cache : () -> Bool,
  cache_file : String,
  f : ((Int32, @list.List[@micromega_core.NFormula[@micromega_core.Q]])) -> QRes raise,
) -> ((Int32, @list.List[@micromega_core.NFormula[@micromega_core.Q]])) -> QRes raise {
  mm_memo_opt(
    (h, o : Int32) => @micromega_core.McHash::hash_elt(x => x, h, o),
    @micromega_core.McHash::hash_q,
    (a : Int32, b : Int32) => a == b,
    @micromega_core.McHash::eq_q,
    use_cache,
    cache_file,
    f,
  )
}

///|
/// [memo_lia]
let memo_lia : (
  (Int32, @list.List[@micromega_core.NFormula[@micromega_core.Z]]),
) -> ZRes raise = cache_z_memo_opt(use_lia_cache.get, ".lia.cache", bs => {
  lift_pexpr_prover(s => certificate_lia(bs.0, s), bs.1)
})

///|
/// [memo_nlia]
let memo_nlia : (
  (Int32, @list.List[@micromega_core.NFormula[@micromega_core.Z]]),
) -> ZRes raise = cache_z_memo_opt(use_nia_cache.get, ".nia.cache", bs => {
  lift_pexpr_prover(s => certificate_nlia(bs.0, s), bs.1)
})

///|
/// [memo_nra]
let memo_nra : (
  (Int32, @list.List[@micromega_core.NFormula[@micromega_core.Q]]),
) -> QRes raise = cache_q_memo_opt(use_nra_cache.get, ".nra.cache", os => {
  lift_pexpr_prover(s => Certificate::nlinear_prover(os.0, s), os.1)
})

///|
/// The type of the provers over Q.
type QProver[O] = McProver[
  O,
  @micromega_core.Q,
  @micromega_core.Psatz[@micromega_core.Q],
  (Int32, @list.List[@micromega_core.Q]),
]

///|
/// The type of the provers over Z.
type ZProver[O] = McProver[
  O,
  @micromega_core.Z,
  @micromega_core.ZArithProof,
  (Int32, @list.List[@micromega_core.Z]),
]

///|
/// [pp_psatz pp_q]
fn pp_psatz_q(
  o : StringBuilder,
  p : @micromega_core.Psatz[@micromega_core.Q],
) -> Unit {
  @micromega_core.McPrinter::pp_psatz(pp_q, o, p)
}

///|
/// [linear_prover_Q]
fn linear_prover_q() -> QProver[Int32] {
  {
    get_option: lra_proof_depth.get,
    prover: (o, l) => {
      lift_pexpr_prover(s => Certificate::linear_prover_with_cert(o, s), l)
    },
    hyps: hyps_of_cone,
    compact: compact_cone,
    pp_prf: pp_psatz_q,
  }
}

///|
/// [linear_prover_R]
fn linear_prover_r() -> QProver[Int32] {
  {
    get_option: lra_proof_depth.get,
    prover: (o, l) => {
      lift_pexpr_prover(s => Certificate::linear_prover_with_cert(o, s), l)
    },
    hyps: hyps_of_cone,
    compact: compact_cone,
    pp_prf: pp_psatz_q,
  }
}

///|
/// [nlinear_prover_R]
fn nlinear_prover_r() -> QProver[Int32] {
  {
    get_option: lra_proof_depth.get,
    prover: (o, l) => memo_nra((o, l)),
    hyps: hyps_of_cone,
    compact: compact_cone,
    pp_prf: pp_psatz_q,
  }
}

///|
/// [non_linear_prover_Q str o]
fn non_linear_prover_q(str : String, o : Int32?) -> QProver[ProverName] {
  {
    get_option: () => (str, o),
    prover: (o, l) => call_csdpcert_q(o, l),
    hyps: hyps_of_cone,
    compact: compact_cone,
    pp_prf: pp_psatz_q,
  }
}

///|
/// [non_linear_prover_R str o]
fn non_linear_prover_r(str : String, o : Int32?) -> QProver[ProverName] {
  {
    get_option: () => (str, o),
    prover: (o, l) => call_csdpcert_q(o, l),
    hyps: hyps_of_cone,
    compact: compact_cone,
    pp_prf: pp_psatz_q,
  }
}

///|
/// [non_linear_prover_Z str o]
fn non_linear_prover_z(str : String, o : Int32?) -> ZProver[ProverName] {
  {
    get_option: () => (str, o),
    prover: (o, l) => {
      lift_ratproof(
        l => {
          (
            call_csdpcert_z(o, l) :
            CertificateRes[@micromega_core.Psatz[@micromega_core.Z], Unit])
        },
        l,
      )
    },
    hyps: hyps_of_pt,
    compact: compact_pt,
    pp_prf: @micromega_core.McPrinter::pp_proof_term,
  }
}

///|
/// [linear_Z]
fn linear_z() -> ZProver[Int32] {
  {
    get_option: get_lia_option,
    prover: (o, l) => memo_lia((o, l)),
    hyps: hyps_of_pt,
    compact: compact_pt,
    pp_prf: @micromega_core.McPrinter::pp_proof_term,
  }
}

///|
/// [nlinear_Z]
fn nlinear_z() -> ZProver[Int32] {
  {
    get_option: get_lia_option,
    prover: (o, l) => memo_nlia((o, l)),
    hyps: hyps_of_pt,
    compact: compact_pt,
    pp_prf: @micromega_core.McPrinter::pp_proof_term,
  }
}

///|
/// [exfalso_if_concl_not_Prop]
fn exfalso_if_concl_not_prop() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let concl = gl.concl()
    if is_prop(env, sigma, concl) {
      @tactics.tcl_idtac()
    } else {
      @tactics.exfalso()
    }
  })
}

///|
/// [micromega_gen parse_arith pre_process cnf spec dumpexpr prover tac]
fn[O, C, P, M] micromega_gen(
  parse_arith : (@micromega_core.Kind, McEnv, @kernel.Constr, McGl) -> (
    @micromega_core.Formula[C],
    McEnv,
  ) raise,
  pre_process : (@micromega_core.Positive, McFormula[C]) -> McFormula[C],
  cnf : (@micromega_core.Kind, McFormula[C]) -> (
    McCnf[C],
    @micromega_core.Trace[(Int32, @kernel.Constr)],
  ),
  spec : () -> DomainSpec[C, P] raise,
  dumpexpr : () -> DumpExpr[C] raise,
  prover : McProver[O, C, P, M],
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @tactics.tcl_then(
    exfalso_if_concl_not_prop(),
    micromega_gen_aux(
      parse_arith, pre_process, cnf, spec, dumpexpr, prover, tac,
    ),
  )
}

///|
/// [micromega_genr prover tac]
fn[O, M] micromega_genr(
  prover : McProver[
    O,
    @micromega_core.Q,
    @micromega_core.Psatz[@micromega_core.Q],
    M,
  ],
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @tactics.tcl_then(
    exfalso_if_concl_not_prop(),
    micromega_genr_aux(prover, tac),
  )
}

///|
/// [Mc.cnfQ]
fn mm_cnf_q(
  k : @micromega_core.Kind,
  f : McFormula[@micromega_core.Q],
) -> (McCnf[@micromega_core.Q], @micromega_core.Trace[(Int32, @kernel.Constr)]) {
  @micromega_core.cnf_q(k, f)
}

///|
/// [Mc.cnfZ]
fn mm_cnf_z(
  k : @micromega_core.Kind,
  f : McFormula[@micromega_core.Z],
) -> (McCnf[@micromega_core.Z], @micromega_core.Trace[(Int32, @kernel.Constr)]) {
  @micromega_core.cnf_z(k, f)
}

///|
/// [fun _ x -> x]
fn[C] mm_no_pre_process(
  _mt : @micromega_core.Positive,
  x : McFormula[C],
) -> McFormula[C] {
  x
}

///|
/// [mp_lra_Q tac]
pub fn mp_lra_q(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  micromega_gen(
    parse_qarith,
    mm_no_pre_process,
    mm_cnf_q,
    qq_domain_spec,
    dump_qexpr,
    linear_prover_q(),
    tac,
  )
}

///|
/// [mp_wlra_Q w t]
pub fn mp_wlra_q(w : String, t : @kernel.Constr) -> @engine.Tactic[Unit] {
  micromega_wit_gen(
    mm_no_pre_process,
    mm_cnf_q,
    qq_domain_spec,
    linear_prover_q(),
    w,
    t,
  )
}

///|
/// [mp_lra_R tac]
pub fn mp_lra_r(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  micromega_genr(linear_prover_r(), tac)
}

///|
/// [mp_lia tac]
pub fn mp_lia(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  micromega_gen(
    parse_zarith,
    mm_no_pre_process,
    mm_cnf_z,
    zz_domain_spec,
    dump_zexpr,
    linear_z(),
    tac,
  )
}

///|
/// [mp_wlia w t]
pub fn mp_wlia(w : String, t : @kernel.Constr) -> @engine.Tactic[Unit] {
  micromega_wit_gen(
    mm_no_pre_process,
    mm_cnf_z,
    zz_domain_spec,
    linear_z(),
    w,
    t,
  )
}

///|
/// [mp_nra_Q tac]
pub fn mp_nra_q(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  micromega_gen(
    parse_qarith,
    mm_no_pre_process,
    mm_cnf_q,
    qq_domain_spec,
    dump_qexpr,
    nlinear_prover_r(),
    tac,
  )
}

///|
/// [mp_wnra_Q w t]
pub fn mp_wnra_q(w : String, t : @kernel.Constr) -> @engine.Tactic[Unit] {
  micromega_wit_gen(
    mm_no_pre_process,
    mm_cnf_q,
    qq_domain_spec,
    nlinear_prover_r(),
    w,
    t,
  )
}

///|
/// [mp_nra_R tac]
pub fn mp_nra_r(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  micromega_genr(nlinear_prover_r(), tac)
}

///|
/// [mp_nia tac]
pub fn mp_nia(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  micromega_gen(
    parse_zarith,
    mm_no_pre_process,
    mm_cnf_z,
    zz_domain_spec,
    dump_zexpr,
    nlinear_z(),
    tac,
  )
}

///|
/// [mp_wnia w t]
pub fn mp_wnia(w : String, t : @kernel.Constr) -> @engine.Tactic[Unit] {
  micromega_wit_gen(
    mm_no_pre_process,
    mm_cnf_z,
    zz_domain_spec,
    nlinear_z(),
    w,
    t,
  )
}

///|
/// [mp_sos_Q tac]
pub fn mp_sos_q(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  micromega_gen(
    parse_qarith,
    mm_no_pre_process,
    mm_cnf_q,
    qq_domain_spec,
    dump_qexpr,
    non_linear_prover_q("pure_sos", None),
    tac,
  )
}

///|
/// [mp_wsos_Q w t]
pub fn mp_wsos_q(w : String, t : @kernel.Constr) -> @engine.Tactic[Unit] {
  micromega_wit_gen(
    mm_no_pre_process,
    mm_cnf_q,
    qq_domain_spec,
    non_linear_prover_q("pure_sos", None),
    w,
    t,
  )
}

///|
/// [mp_sos_R tac]
pub fn mp_sos_r(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  micromega_genr(non_linear_prover_r("pure_sos", None), tac)
}

///|
/// [mp_sos_Z tac]
pub fn mp_sos_z(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  micromega_gen(
    parse_zarith,
    mm_no_pre_process,
    mm_cnf_z,
    zz_domain_spec,
    dump_zexpr,
    non_linear_prover_z("pure_sos", None),
    tac,
  )
}

///|
/// [mp_wsos_Z w t]
pub fn mp_wsos_z(w : String, t : @kernel.Constr) -> @engine.Tactic[Unit] {
  micromega_wit_gen(
    mm_no_pre_process,
    mm_cnf_z,
    zz_domain_spec,
    non_linear_prover_z("pure_sos", None),
    w,
    t,
  )
}

///|
/// [mp_psatz_Q i tac]
pub fn mp_psatz_q(
  i : Int32,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  micromega_gen(
    parse_qarith,
    mm_no_pre_process,
    mm_cnf_q,
    qq_domain_spec,
    dump_qexpr,
    non_linear_prover_q("real_nonlinear_prover", Some(i)),
    tac,
  )
}

///|
/// [mp_wpsatz_Q i w t]
pub fn mp_wpsatz_q(
  i : Int32,
  w : String,
  t : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  micromega_wit_gen(
    mm_no_pre_process,
    mm_cnf_q,
    qq_domain_spec,
    non_linear_prover_q("real_nonlinear_prover", Some(i)),
    w,
    t,
  )
}

///|
/// [mp_psatz_R i tac]
pub fn mp_psatz_r(
  i : Int32,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  micromega_genr(non_linear_prover_r("real_nonlinear_prover", Some(i)), tac)
}

///|
/// [mp_psatz_Z i tac]
pub fn mp_psatz_z(
  i : Int32,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  micromega_gen(
    parse_zarith,
    mm_no_pre_process,
    mm_cnf_z,
    zz_domain_spec,
    dump_zexpr,
    non_linear_prover_z("real_nonlinear_prover", Some(i)),
    tac,
  )
}

///|
/// [mp_wpsatz_Z i w t]
pub fn mp_wpsatz_z(
  i : Int32,
  w : String,
  t : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  micromega_wit_gen(
    mm_no_pre_process,
    mm_cnf_z,
    zz_domain_spec,
    non_linear_prover_z("real_nonlinear_prover", Some(i)),
    w,
    t,
  )
}

///|
/// [print_lia_profile ()]
pub fn print_lia_profile() -> Unit {
  let {
    number_of_successes,
    number_of_failures,
    success_pivots,
    failure_pivots,
    average_pivots,
    maximum_pivots,
  } = simplex_get_profile_info()
  @lib.Feedback::msg_notice(
    // successes
    @lib.str("number of successes: ") +
    @lib.int(number_of_successes) +
    @lib.fnl() +
    // success pivots
    @lib.str("number of success pivots: ") +
    @lib.int(success_pivots) +
    @lib.fnl() +
    // failure
    @lib.str("number of failures: ") +
    @lib.int(number_of_failures) +
    @lib.fnl() +
    // failure pivots
    @lib.str("number of failure pivots: ") +
    @lib.int(failure_pivots) +
    @lib.fnl() +
    // Other
    @lib.str("average number of pivots: ") +
    @lib.int(average_pivots) +
    @lib.fnl() +
    @lib.str("maximum number of pivots: ") +
    @lib.int(maximum_pivots) +
    @lib.fnl(),
  )
}
