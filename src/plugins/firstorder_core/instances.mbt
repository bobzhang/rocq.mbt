// Port of plugins/firstorder/instances.ml (+ instances.mli): the
// instantiation of quantified formulas found by unification.
//
// Deviations:
// - [any_identifier] ([AnyId : 'a identifier -> any_identifier]) is
//   [Identifier] itself.
// - [IS = Set.Make(OrderedInstance)] is a [@sorted_set] of
//   [OrderedInstance], whose [Compare] instance is
//   [OrderedInstance.compare] (a decreasing order on the instances), so
//   [IS.elements] lists the instances in the same order as upstream.
//   [GlobRef.UserOrd.compare] is [GlobRef::raw_compare] (PORTING.md,
//   Orders).
// - [Heap.EmptyHeap] is [@clib.EmptyHeap]; [List.nth l 0] on an empty list
//   raises [Failure("nth")]; [CErrors.anomaly] aborts.
// - [instance_tac ~flags (hd, id)] (a [seqtac]) takes the continuation and
//   the sequent as extra arguments.

///|
fn instances_cmp(c1 : @kernel.Constr, c2 : @kernel.Constr) -> Int32 {
  @engine.ConstrData::compare(
    @engine.Unsafe::to_constr(c1),
    @engine.Unsafe::to_constr(c2),
  )
}

///|
fn instances_sub(x : Int32, y : Int32) -> Int32 {
  x - y
}

///|
fn instances_compare_instance(inst1 : Instance, inst2 : Instance) -> Int32 {
  match (inst1, inst2) {
    (Phantom(d1), Phantom(d2)) => instances_cmp(d1, d2)
    (Real(i1, n1), Real(i2, n2)) => {
      let (m1, c1) = i1.repr()
      let (m2, c2) = i2.repr()
      // [((-) =? (-) ==? cmp) m2 m1 n1 n2 c1 c2]
      lex_compare3(
        (a, b, c, d) => lex_compare(instances_sub, instances_sub, a, b, c, d),
        instances_cmp,
        m2,
        m1,
        n1,
        n2,
        c1,
        c2,
      )
    }
    (Phantom(_), Real(i, _)) => if i.is_ground() { -1 } else { 1 }
    (Real(i, _), Phantom(_)) => if i.is_ground() { 1 } else { -1 }
  }
}

///|
fn instances_compare_gr(id1 : Identifier, id2 : Identifier) -> Int32 {
  match (id1, id2) {
    (GoalId, GoalId) => 0
    (GoalId, FormulaId(_)) => 1
    (FormulaId(_), GoalId) => -1
    (FormulaId(id1), FormulaId(id2)) => id1.raw_compare(id2)
  }
}

///|
/// [OrderedInstance]
priv struct OrderedInstance((Instance, Identifier))

///|
impl Compare for OrderedInstance with fn compare(a, b) {
  let (inst1, id1) = a.0
  let (inst2, id2) = b.0
  // we want a __decreasing__ total order
  lex_compare(
    instances_compare_instance, instances_compare_gr, inst2, inst1, id2, id1,
  )
}

///|
impl Eq for OrderedInstance with fn equal(a, b) {
  Compare::compare(a, b) == 0
}

///|
fn instances_do_sequent(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  setref : Ref[@sorted_set.SortedSet[OrderedInstance]],
  triv : Bool,
  id : Identifier,
  seq : Sequent,
  i : Int32,
  dom : @kernel.Constr,
  atoms : Atoms,
) -> Bool raise {
  let flag = Ref(true)
  let phref = Ref(triv)
  let do_atoms = (a1 : Atoms, a2 : Atoms) => {
    let do_pair = (t1 : Atom, t2 : Atom) => {
      match
        unif_atoms(check=!phref.val, seq.state(), env, sigma, i, dom, t1, t2) {
        None => ()
        Some(Phantom(_)) => phref.val = true
        Some(c) => {
          flag.val = false
          setref.val = setref.val.insert(OrderedInstance((c, id)))
        }
      }
    }
    for t in a1.positive {
      for t2 in a2.negative {
        do_pair(t, t2)
      }
    }
    for t in a1.negative {
      for t2 in a2.positive {
        do_pair(t, t2)
      }
    }
  }
  seq.iter_redexes(lf => do_atoms(atoms, lf))
  do_atoms(atoms, seq.make_simple_atoms())
  flag.val && phref.val
}

///|
fn instances_match_one_quantified_hyp(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  setref : Ref[@sorted_set.SortedSet[OrderedInstance]],
  seq : Sequent,
  lf : Formula,
) -> Unit raise {
  match lf.pat {
    LeftPattern(Lforall(i, dom, triv)) | RightPattern(Rexists(i, dom, triv)) =>
      if instances_do_sequent(
          env,
          sigma,
          setref,
          triv,
          lf.id,
          seq,
          i,
          dom,
          lf.atoms,
        ) {
        setref.val = setref.val.insert(OrderedInstance((Phantom(dom), lf.id)))
      }
    _ => abort("Anomaly: can't happen.")
  }
}

///|
fn instances_give_instances(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lf : @list.List[Formula],
  seq : Sequent,
) -> @list.List[(Instance, Identifier)] raise {
  let setref : Ref[@sorted_set.SortedSet[OrderedInstance]] = Ref(
    @sorted_set.SortedSet::empty(),
  )
  for f in lf {
    instances_match_one_quantified_hyp(env, sigma, setref, seq, f)
  }
  @list.List(setref.val.to_array().map(x => x.0))
}

// collector for the engine

///|
/// [collect_quantified env sigma seq]
pub fn collect_quantified(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  seq : Sequent,
) -> (@list.List[Formula], Sequent) {
  // This works because the only caller of this function ensures that at
  // this point we only have formulae with priority lower than forall /
  // exists.
  let (hd, seq1) = seq.take_formula(env, sigma) catch {
    @clib.EmptyHeap => return (@list.List([]), seq)
  }
  match hd.pat {
    LeftPattern(Lforall(_, _, _)) | RightPattern(Rexists(_, _, _)) => {
      let (q, seq2) = collect_quantified(env, sigma, seq1)
      (q.prepend(hd), seq2)
    }
    _ => (@list.List([]), seq)
  }
}

// open instances processor

///|
let instances_dummy_bvid : String = "x"

///|
fn instances_mk_open_instance(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  _id : @kernel.GlobRef,
  idc : @kernel.Constr,
  c : Item,
) -> (@engine.EvarMap, @kernel.RelContext, @kernel.Constr) raise {
  let (m, t) = c.repr()
  let var_id = {
    let typ = @pretyping.get_type_of(env, sigma, idc)
    // since we know we will get a product, reduction is not too expensive
    let (nam, _, _) = @engine.dest_prod(
      sigma,
      @pretyping.whd_all(env, sigma, typ),
    )
    match nam.name {
      Name(id) => id
      Anonymous => instances_dummy_bvid
    }
  }
  let revt = @kernel.substl(Array::makei(m, i => @engine.mk_rel(m - i)), t)
  fn aux(
    n : Int32,
    avoid : @sorted_set.SortedSet[String],
    env : @kernel.Env,
    sigma : @engine.EvarMap,
    decls : @list.List[@kernel.RelDecl],
  ) -> (@engine.EvarMap, @list.List[@kernel.RelDecl]) raise {
    if n == 0 {
      (sigma, decls)
    } else {
      let nid = @tactics.fresh_id_in_env(avoid, var_id, env)
      let (sigma, (c, s)) = @engine.new_type_evar(
        env, sigma, @engine.univ_flexible,
      )
      let decl = @kernel.RelDecl::LocalAssum(
        { name: Name(nid), relevance: @engine.ESorts::relevance_of_sort(s), },
        c,
      )
      aux(
        n - 1,
        avoid.insert(nid),
        @engine.push_rel(decl, env),
        sigma,
        decls.prepend(decl),
      )
    }
  }

  let (sigma, decls) = aux(
    m,
    @sorted_set.SortedSet::empty(),
    env,
    sigma,
    @list.List([]),
  )
  (sigma, { decls, }, revt)
}

// tactics

///|
fn instances_left_instance_tac(
  flags : Flags,
  inst : Instance,
  id : @kernel.GlobRef,
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    match inst {
      Phantom(dom) =>
        if seq.lookup(env, sigma, (id, None)) {
          @tactics.tcl_fail(@lib.str("already done"))
        } else {
          @tactics.tcl_thens(
            @tactics.cut(dom),
            @list.List([
              @tactics.tcl_thenlist(
                @list.List([
                  @tactics.introf(),
                  @engine.tcl_bind(@tactics.pf_constr_of_global(id), idc => {
                    @engine.Goal::enter(gl => {
                      let id0 = rules_first_hyp_id(gl)
                      @tactics.generalize(
                        @list.List([@kernel.mk_app(idc, [@engine.mk_var(id0)])]),
                      )
                    })
                  }),
                  @tactics.introf(),
                  @tactics.tcl_solve(
                    @list.List([
                      wrap(
                        flags~,
                        1,
                        false,
                        cont,
                        seq.record(env, (id, None)).deepen(),
                      ),
                    ]),
                  ),
                ]),
              ),
              @tactics.tcl_try(@tactics.assumption()),
            ]),
          )
        }
      Real(c, _) =>
        if seq.lookup(env, sigma, (id, Some(c))) {
          @tactics.tcl_fail(@lib.str("already done"))
        } else {
          let special_generalize = if !c.is_ground() {
            @engine.tcl_bind(@tactics.pf_constr_of_global(id), idc => {
              @engine.Goal::enter(gl => {
                let env = gl.env()
                let sigma = gl.sigma()
                let (evmap, rc, ot) = instances_mk_open_instance(
                  env, sigma, id, idc, c,
                )
                let gt = @kernel.it_mk_lambda_or_letin(
                  @kernel.mk_app(idc, [ot]),
                  rc,
                )
                let (evmap, _) = @pretyping.type_of(env, evmap, gt) catch {
                  e =>
                    if @lib.CErrors::noncritical(e) {
                      @lib.user_err(
                        @lib.str(
                          "Untypable instance, maybe higher-order non-prenex quantification",
                        ),
                      )
                    } else {
                      raise e
                    }
                }
                @engine.tcl_then(
                  @engine.PvUnsafe::tcl_evars(evmap),
                  @tactics.generalize(@list.List([gt])),
                )
              })
            })
          } else {
            @engine.tcl_bind(@tactics.pf_constr_of_global(id), idc => {
              @tactics.generalize(
                @list.List([@kernel.mk_app(idc, [c.repr().1])]),
              )
            })
          }
          @tactics.tcl_thenlist(
            @list.List([
              special_generalize,
              @tactics.introf(),
              @tactics.tcl_solve(
                @list.List([
                  wrap(
                    flags~,
                    1,
                    false,
                    cont,
                    seq.record(env, (id, Some(c))).deepen(),
                  ),
                ]),
              ),
            ]),
          )
        }
    }
  })
}

///|
fn instances_right_instance_tac(
  flags : Flags,
  inst : Instance,
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(_gl => {
    match inst {
      Phantom(dom) =>
        @tactics.tcl_thens(
          @tactics.cut(dom),
          @list.List([
            @tactics.tcl_thenlist(
              @list.List([
                @tactics.introf(),
                @engine.Goal::enter(gl => {
                  let id0 = rules_first_hyp_id(gl)
                  @tactics.split(
                    @proofs.ImplicitBindings(@list.List([@engine.mk_var(id0)])),
                  )
                }),
                @tactics.tcl_solve(
                  @list.List([wrap(flags~, 0, true, cont, seq.deepen())]),
                ),
              ]),
            ),
            @tactics.tcl_try(@tactics.assumption()),
          ]),
        )
      Real(c, _) =>
        if c.is_ground() {
          @tactics.tcl_then(
            @tactics.split(@proofs.ImplicitBindings(@list.List([c.repr().1]))),
            @tactics.tcl_solve(
              @list.List([wrap(flags~, 0, true, cont, seq.deepen())]),
            ),
          )
        } else {
          @tactics.tcl_fail(@lib.str("not implemented ... yet"))
        }
    }
  })
}

///|
fn instances_instance_tac(
  flags : Flags,
  inst : (Instance, Identifier),
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  let (hd, id) = inst
  match id {
    GoalId => instances_right_instance_tac(flags, hd, cont, seq)
    FormulaId(id) => instances_left_instance_tac(flags, hd, id, cont, seq)
  }
}

///|
/// [quantified_tac ~flags lf backtrack continue seq]
pub fn quantified_tac(
  flags~ : Flags,
  lf : @list.List[Formula],
  backtrack : @engine.Tactic[Unit],
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let insts = instances_give_instances(env, sigma, lf, seq)
    @tactics.tcl_orelse(
      @tactics.tcl_first(
        insts.map(inst => instances_instance_tac(flags, inst, cont, seq)),
      ),
      backtrack,
    )
  })
}
