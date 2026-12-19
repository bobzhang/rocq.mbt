// Port of tactics/elim.ml: case analysis with intro patterns ([case_tac])
// and the [decompose] tactics.
//
// Deviations:
// * [elim_kind] is the private enum [ElimKind] ([ElimCase(dep)] /
//   [ElimElim]); [general_elim_using], [elim_on_ba], [general_decompose*],
//   [head_in], [decompose_*] and [tmphyp_name] carry the prefix [elim_].
// * [List.last] on an empty list raises [Failure("List.last")]; the
//   [List.firstn] failure of [elim_on_ba] is an anomaly, as upstream.
// * [Environ.QInd.equal] is [==] (the canonical equality);
//   [extract_mrectype] returns an [Option] instead of raising
//   [Not_found].
// * [case_tac]'s specification [(ind, u, args)] is a tuple
//   [(@kernel.Inductive, @kernel.Instance, Array[@kernel.Constr])].

///|
priv enum ElimKind {
  ElimCase(Bool)
  ElimElim
}

///|
/// Find the right elimination suffix corresponding to the sort of the goal;
/// [c] should be of type [A1->.. An->B] with [B] an inductive definition.
fn elim_general_elim_using(
  mk_elim : ElimKind,
  spec : (@kernel.Inductive, @kernel.Instance, Array[@kernel.Constr]),
  id : String,
) -> @engine.Tactic[Unit] {
  let (ind, u, args) = spec
  match mk_elim {
    ElimCase(dep) =>
      @proofs.case_pf(
        dep~,
        (@engine.mk_var(id), @kernel.mk_app(@engine.mk_ind_u(ind, u), args)),
      )
    ElimElim =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let sort = @pretyping.get_sort_quality_or_set_of(env, sigma, gl.concl())
        let flags = @pretyping.elim_flags()
        let gr = lookup_eliminator(env, ind, sort)
        let (sigma, elim) = sigma.fresh_global(env, gr)
        let elimt = @pretyping.get_type_of(env, sigma, elim)
        // applying elimination_scheme just a little modified
        let elimclause = @proofs.mk_clenv_from(env, sigma, (elim, elimt))
        let indmv = match @proofs.clenv_arguments(elimclause).last() {
          Some(mv) => mv
          None => raise Failure("List.last")
        }
        let elimclause = @proofs.clenv_instantiate(
          indmv,
          elimclause,
          (@engine.mk_var(id), @kernel.mk_app(@engine.mk_ind_u(ind, u), args)),
        )
        @proofs.res_pf(flags~, elimclause)
      })
  }
}

// computing the case/elim combinators

///|
fn elim_on_ba(
  tac : (@list.List[@kernel.NamedDecl]) -> @engine.Tactic[Unit] raise,
  nassums : Int32,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let hyps = gl.hyps()
    if nassums < 0 || hyps.length() < nassums {
      @lib.CErrors::anomaly(@lib.str("make_elim_branch_assumptions."))
    }
    let branches = hyps.take(nassums).rev()
    tac(branches)
  })
}

///|
/// [case_tac dep names tac (ind, u, args) c]: case analysis on the
/// hypothesis [c], introducing the arguments of each branch following
/// [names]; [tac] is then called with the remaining patterns and the new
/// hypotheses of the branch.
pub fn case_tac(
  dep : Bool,
  names : @proofs.OrAndIntroPattern?,
  tac : (@proofs.IntroPatterns, @list.List[@kernel.NamedDecl]) -> @engine.Tactic[
    Unit,
  ] raise,
  spec : (@kernel.Inductive, @kernel.Instance, Array[@kernel.Constr]),
  c : String,
) -> @engine.Tactic[Unit] {
  let (ind, u, _) = spec
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let branchsigns = compute_constructor_signatures(
      env,
      rec_flag=false,
      (ind, u),
    )
    let brnames = compute_induction_names(false, branchsigns, names)
    let after_tac = (i : Int32) => {
      let branchnames = brnames[i]
      let n1 = branchsigns[i].length()
      let n2 = branchnames.length()
      let ((l1, l2), l3) = if n1 < n2 {
        ((branchnames.take(n1), branchnames.drop(n1)), @list.List([]))
      } else {
        ((branchnames, @list.List([])), @list.List::repeat(n1 - n2, false))
      }
      @engine.Goal::enter(gl => {
        let old = gl.env()
        @engine.tcl_then(
          @engine.tcl_then(intro_patterns(false, l1), intros_clearing(l3)),
          @engine.Goal::enter(gl => {
            let is_new = (d : @kernel.NamedDecl) => !old.mem_named(d.id())
            tac(l2, gl.hyps().filter(is_new).rev())
          }),
        )
      })
    }
    let branchtacs = @list.List(Array::makei(branchsigns.length(), after_tac))
    @engine.tcl_then(
      elim_general_elim_using(ElimCase(dep), spec, c),
      @engine.tcl_extend(@list.List([]), tcl_idtac(), branchtacs),
    )
  })
}

// The following tactic Decompose repeatedly applies the elimination(s)
// rule(s) of the types satisfying the predicate ``recognizer'' onto a
// certain hypothesis. For example :
//
//    Goal (y:nat){x:nat | (le O x)/\(le x y)}->{x:nat | (le O x)}.
//    Intros y H.
//    Decompose [sig and] H;EAuto.
//    Qed.
//
// Another example :
//
//    Goal (A,B,C:Prop)(A/\B/\C \/ B/\C \/ C/\A) -> C.
//    Intros A B C H; Decompose [and or] H; Assumption.
//    Qed.

///|
fn elim_general_decompose_aux(
  recognizer : (@kernel.Env, @engine.EvarMap, (String, @kernel.Constr)) -> Bool raise,
  id : String,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let ((ind, u), t) = @pretyping.reduce_to_atomic_ind(
      env,
      sigma,
      @pretyping.get_type_of(env, sigma, @engine.mk_var(id)),
    )
    let (_, args) = @engine.decompose_app_e(sigma, t)
    let (rec_flag, mkelim) = match
      env.lookup_mind(ind.mind).mind_packets[ind.idx].mind_record {
      NotRecord => (true, ElimElim)
      FakeRecord | PrimRecord(_) => (false, ElimCase(false))
    }
    let branchsigns = compute_constructor_signatures(env, rec_flag~, (ind, u))
    let next_tac : (@list.List[@kernel.NamedDecl]) -> @engine.Tactic[Unit] raise = bas => {
      let map = (id : String) => {
        if_on_hyp(
          recognizer,
          id => elim_general_decompose_aux(recognizer, id),
          _ => tcl_idtac(),
          id,
        )
      }
      tcl_map(map, @engine.ids_of_named_context(bas))
    }
    let after_tac = (i : Int32) => {
      let nassums = branchsigns[i].length()
      @engine.tcl_then(
        @engine.tcl_then(
          tcl_do(nassums, intro()),
          clear(@list.List::singleton(id)),
        ),
        elim_on_ba(next_tac, nassums),
      )
    }
    let branchtacs = @list.List(Array::makei(branchsigns.length(), after_tac))
    @engine.tcl_then(
      elim_general_elim_using(mkelim, (ind, u, args), id),
      @engine.tcl_extend(@list.List([]), tcl_idtac(), branchtacs),
    )
  })
}

// We should add a COMPLETE to be sure that the created hypothesis doesn't
// stay if no elimination is possible

///|
/// Best strategies but loss of compatibility
let elim_tmphyp_name : String = "_TmpHyp"

///|
fn elim_general_decompose(
  recognizer : (@kernel.Env, @engine.EvarMap, (String, @kernel.Constr)) -> Bool raise,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let typc = @pretyping.get_type_of(env, sigma, c)
    tcl_thens(
      cut(typc),
      @list.List([
        intro_using_then(elim_tmphyp_name, id => {
          if_on_hyp(
            recognizer,
            id => elim_general_decompose_aux(recognizer, id),
            id => clear(@list.List::singleton(id)),
            id,
          )
        }),
        exact_no_check(c),
      ]),
    )
  })
}

///|
fn elim_head_in(
  indl : @list.List[(@kernel.Inductive, @kernel.Instance)],
  t : @kernel.Constr,
  gl : @engine.Goal,
) -> Bool {
  let sigma = gl.sigma()
  match @pretyping.extract_mrectype(sigma, t) {
    Some((ity, _)) => indl.iter().any(i => i.0 == ity.0)
    None => false
  }
}

///|
fn elim_decompose_these(
  c : @kernel.Constr,
  l : @list.List[@kernel.Inductive],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let indl = l.map(x => (x, @engine.EInstance::empty()))
    elim_general_decompose((_, _, d) => elim_head_in(indl, d.1, gl), c)
  })
}

///|
fn elim_decompose_and(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  elim_general_decompose((env, sigma, d) => is_record(env, sigma, d.1), c)
}

///|
fn elim_decompose_or(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  elim_general_decompose((env, sigma, d) => is_disjunction(env, sigma, d.1), c)
}

///|
/// [h_decompose l c]: decomposes [c] along the inductive types of [l].
pub fn h_decompose(
  l : @list.List[@kernel.Inductive],
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  elim_decompose_these(c, l)
}

///|
/// [h_decompose_or c]: decomposes [c] along disjunctions.
pub fn h_decompose_or(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  elim_decompose_or(c)
}

///|
/// [h_decompose_and c]: decomposes [c] along conjunctions (records).
pub fn h_decompose_and(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  elim_decompose_and(c)
}
