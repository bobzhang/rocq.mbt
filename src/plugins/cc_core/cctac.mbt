// Port of plugins/cc/cctac.ml (+ cctac.mli): the interface between the
// congruence-closure algorithm and Rocq (the tactics [congruence],
// [simple congruence] and [f_equal]).
//
// Deviations:
// - The polymorphic variants returned by [atom_of_constr],
//   [quantified_atom_of_constr] and [litteral_of_constr] ([`Eq], [`Other],
//   [`Neq], [`Nother], [`Rule], [`Nrule]) are the private enum [Litteral].
// - Errors. [Not_found] (raised by [decompose_term] and the pattern
//   functions, caught by [litteral_of_constr]) is [@clib.NotFound]; the
//   handlers look through location wrappers. In [negative_concl_introf]
//   the guarded match is a sequence of [if .. is .. && ..] tests (the
//   guards, which may raise through [rocq_False ()] / [rocq_not ()], are
//   evaluated in the same order).
// - Evaluation order. OCaml evaluates function arguments, tuple components
//   and list elements right to left; where both sides can raise or print
//   (the [Rocqlib.lib_ref] lookups, which raise when a reference is not
//   registered, and [decompose_term]), the right side is computed first:
//   [ATerm.mkAppli (.., decompose_term a), decompose_term b] decomposes [b]
//   first, [`Eq (args.(0), decompose_term .. args.(1), decompose_term ..
//   args.(2))] decomposes [args.(2)] first, the list of [tclTHENS] is built
//   before its first argument, and [f_equal]'s [cuts] builds the inner cuts
//   first.
// - [Proofview.Goal.enter_one ~__LOC__] is [@engine.Goal::enter_one];
//   the module-level tactics [whd_in_concl], [negative_concl_introf] and
//   [f_equal] are functions of no argument.
// - Local functions whose names clash with other packages' or are too
//   generic ([assert_before], [whd], [whd_delta], [id]) are prefixed with
//   [cctac_]; [whd_all] is [@pretyping.whd_all] directly; the local
//   functions of [cc_tactic] and [f_equal] ([pr_missing], [cut_eq],
//   [cuts]) are top-level private functions, and the first argument of
//   [tclORELSE] in [cc_tactic] is [cc_tactic_solve].

///|
fn rocq_f_equal() -> @kernel.GlobRef raise {
  @library.lib_ref("core.eq.congr")
}

///|
fn rocq_eq_rect() -> @kernel.GlobRef raise {
  @library.lib_ref("core.eq.rect")
}

///|
fn rocq_refl_equal() -> @kernel.GlobRef raise {
  @library.lib_ref("core.eq.refl")
}

///|
fn rocq_sym_eq() -> @kernel.GlobRef raise {
  @library.lib_ref("core.eq.sym")
}

///|
fn rocq_trans_eq() -> @kernel.GlobRef raise {
  @library.lib_ref("core.eq.trans")
}

///|
fn rocq_eq() -> @kernel.GlobRef raise {
  @library.lib_ref("core.eq.type")
}

///|
fn rocq_false() -> @kernel.GlobRef raise {
  @library.lib_ref("core.False.type")
}

///|
fn rocq_not() -> @kernel.GlobRef raise {
  @library.lib_ref("core.not.type")
}

///|
fn cctac_whd(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.clos_whd_flags(@kernel.red_betaiotazeta, env, sigma, t)
}

///|
fn cctac_whd_delta(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.clos_whd_flags(@kernel.red_all, env, sigma, t)
}

///|
/// [(if b then whd else whd_delta) env sigma t]
fn cctac_whd_b(
  b : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  if b {
    cctac_whd(env, sigma, t)
  } else {
    cctac_whd_delta(env, sigma, t)
  }
}

///|
/// [whd_in_concl]
fn whd_in_concl() -> @engine.Tactic[Unit] {
  @tactics.reduct_in_concl(
    cast=true,
    check=false,
    ((env, sigma, c) => @pretyping.whd_all(env, sigma, c), DEFAULTcast),
  )
}

// decompose member of equality in an applicative format

///|
/// [sf_of env sigma c] (FIXME: evar leak)
fn sf_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Sort raise {
  @engine.ESorts::kind(sigma, @pretyping.sort_of(env, sigma, c).1)
}

///|
fn decompose_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> ATerm raise {
  // Not as upstream, which recurses into every argument: the last argument
  // of an application is followed by a loop, so that deep terms do not
  // exhaust a small stack (a browser's); the steps are the same, in the
  // same order.
  let spine : Array[(ATerm, Array[ATerm])] = []
  let leaf = for t = t {
    let c = @engine.kind(sigma, cctac_whd(env, sigma, t))
    match c {
      App(f, args) if args.length() > 0 => {
        let tf = decompose_term(env, sigma, f)
        let targs = args[:args.length() - 1].map(a => {
          decompose_term(env, sigma, a)
        })
        spine.push((tf, targs))
        continue args[args.length() - 1]
      }
      _ => break decompose_term_node(env, sigma, t, c)
    }
  }
  let mut r = leaf
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let (tf, targs) = spine[i]
    targs.push(r)
    r = targs.fold(init=tf, (s, t) => ATerm::mk_appli(s, t))
  }
  r
}

///|
/// The cases of [decompose_term] on [t], whose weak head normal form is [c]
/// (see there).
fn decompose_term_node(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  c : @kernel.Constr,
) -> ATerm raise {
  match c {
    App(f, args) => {
      let tf = decompose_term(env, sigma, f)
      let targs = args.map(a => decompose_term(env, sigma, a))
      targs.fold(init=tf, (s, t) => ATerm::mk_appli(s, t))
    }
    Prod(_, a, b) if @engine.Vars::noccurn(sigma, 1, b) => {
      let b = @engine.pop(b)
      let sort_b = sf_of(env, sigma, b)
      let sort_a = sf_of(env, sigma, a)
      let tb = decompose_term(env, sigma, b)
      let ta = decompose_term(env, sigma, a)
      ATerm::mk_appli(
        ATerm::mk_appli(ATerm::mk_product(sort_a, sort_b), ta),
        tb,
      )
    }
    Construct(cstr, u) => {
      let u = @engine.EInstance::kind(sigma, u)
      let oib = env.lookup_mind(cstr.ind.mind)
      let nargs = @pretyping.constructor_nallargs(env, cstr)
      ATerm::mk_constructor(env, {
        ci_constr: Construct((cstr, u)),
        ci_arity: nargs,
        ci_nhyps: nargs - oib.mind_nparams,
      })
    }
    Ind(ind, u) => {
      let u = @engine.EInstance::kind(sigma, u)
      let canon_mind = @kernel.KerPair::make1(ind.mind.canonical)
      let canon_ind = { ..ind, mind: canon_mind, }
      ATerm::mk_symb(Ind(canon_ind, u))
    }
    Const(c, u) => {
      let u = @engine.EInstance::kind(sigma, u)
      let canon_const = @kernel.KerPair::make1(c.canonical)
      ATerm::mk_symb(Const(canon_const, u))
    }
    Proj(p, _, c) => {
      let p_ = p.canonize()
      let c = @pretyping.expand_projection(env, sigma, p_, c, @list.List([]))
      decompose_term(env, sigma, c)
    }
    String(s) =>
      ATerm::mk_constructor(env, {
        ci_constr: String(s),
        ci_arity: 0,
        ci_nhyps: 0,
      })
    Int(i) =>
      ATerm::mk_constructor(env, {
        ci_constr: Int(i),
        ci_arity: 0,
        ci_nhyps: 0,
      })
    Float(f) =>
      ATerm::mk_constructor(env, {
        ci_constr: Float(f),
        ci_arity: 0,
        ci_nhyps: 0,
      })
    _ => {
      let t = @engine.strip_outer_cast(sigma, t)
      if @engine.Vars::closed0(sigma, t) {
        ATerm::mk_symb(
          @engine.to_constr(abort_on_undefined_evars=false, sigma, t),
        )
      } else {
        raise @clib.NotFound
      }
    }
  }
}

// decompose equality in members and type

///|
/// The polymorphic variants of [atom_of_constr] and [litteral_of_constr].
priv enum Litteral {
  LEq(@kernel.Constr, ATerm, ATerm)
  LOther(ATerm)
  LNeq(@kernel.Constr, ATerm, ATerm)
  LNother(ATerm)
  LRule((Int32, PattKind, CcPattern, PattKind, CcPattern))
  LNrule((Int32, PattKind, CcPattern, PattKind, CcPattern))
}

///|
fn atom_of_constr(
  b : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
) -> Litteral raise {
  let wh = cctac_whd_b(b, env, sigma, term)
  let kot = @engine.kind(sigma, wh)
  match kot {
    App(f, args) =>
      if @engine.is_ref_x(env, sigma, rocq_eq(), f) && args.length() == 3 {
        let t2 = decompose_term(env, sigma, args[2])
        let t1 = decompose_term(env, sigma, args[1])
        LEq(args[0], t1, t2)
      } else {
        LOther(decompose_term(env, sigma, term))
      }
    _ => LOther(decompose_term(env, sigma, term))
  }
}

///|
fn pattern_of_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (CcPattern, @sorted_set.SortedSet[Int32]) raise {
  match @engine.kind(sigma, cctac_whd(env, sigma, c)) {
    App(f, args) => {
      let pargs = []
      let lrels = []
      for a in args {
        let (p, r) = pattern_of_constr(env, sigma, a)
        pargs.push(p)
        lrels.push(r)
      }
      let rev_pargs = @list.List(pargs).rev()
      match @engine.kind(sigma, f) {
        Rel(i) =>
          (
            PVar(i, rev_pargs),
            lrels.fold(init=@sorted_set.SortedSet::singleton(i), (acc, s) => {
              acc.union(s)
            }),
          )
        _ => {
          let pf = decompose_term(env, sigma, f)
          (
            PApp(pf, rev_pargs),
            lrels.fold(init=@sorted_set.SortedSet::empty(), (acc, s) => {
              acc.union(s)
            }),
          )
        }
      }
    }
    Prod(_, a, b) if @engine.Vars::noccurn(sigma, 1, b) => {
      let b = @engine.pop(b)
      let (pa, sa) = pattern_of_constr(env, sigma, a)
      let (pb, sb) = pattern_of_constr(env, sigma, b)
      let sort_b = sf_of(env, sigma, b)
      let sort_a = sf_of(env, sigma, a)
      (
        PApp(ATerm::mk_product(sort_a, sort_b), @list.List([pa, pb])),
        sa.union(sb),
      )
    }
    Rel(i) => (PVar(i, @list.List([])), @sorted_set.SortedSet::singleton(i))
    _ => {
      let pf = decompose_term(env, sigma, c)
      (PApp(pf, @list.List([])), @sorted_set.SortedSet::empty())
    }
  }
}

///|
fn non_trivial(p : CcPattern) -> Bool {
  match p {
    PVar(_, Empty) => false
    _ => true
  }
}

///|
fn has_open_head(p : CcPattern) -> Bool {
  match p {
    PVar(_, More(_, tail=_)) => true
    PApp(_, args) => args.any(has_open_head)
    _ => false
  }
}

///|
fn patterns_of_constr(
  b : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  nrels : Int32,
  term : @kernel.Constr,
) -> (Int32, PattKind, CcPattern, PattKind, CcPattern) raise {
  let (f, args) = @engine.dest_app(sigma, cctac_whd_b(b, env, sigma, term)) catch {
    @kernel.DestKO => raise @clib.NotFound
    e => raise e
  }
  if @engine.is_ref_x(env, sigma, rocq_eq(), f) && args.length() == 3 {
    let (patt1, rels1) = pattern_of_constr(env, sigma, args[1])
    let (patt2, rels2) = pattern_of_constr(env, sigma, args[2])
    let valid1 = if rels1.length() != nrels {
      CreatesVariables
    } else if has_open_head(patt1) {
      CreatesVariables // consider open head as variable-creating
    } else if non_trivial(patt1) {
      Normal
    } else {
      Trivial(@engine.to_constr(abort_on_undefined_evars=false, sigma, args[0]))
    }
    let valid2 = if rels2.length() != nrels {
      CreatesVariables
    } else if has_open_head(patt2) {
      CreatesVariables // consider open head as variable-creating
    } else if non_trivial(patt2) {
      Normal
    } else {
      Trivial(@engine.to_constr(abort_on_undefined_evars=false, sigma, args[0]))
    }
    if !(valid1 is CreatesVariables) || !(valid2 is CreatesVariables) {
      (nrels, valid1, patt1, valid2, patt2)
    } else {
      raise @clib.NotFound
    }
  } else {
    raise @clib.NotFound
  }
}

///|
fn quantified_atom_of_constr(
  b : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  nrels : Int32,
  term : @kernel.Constr,
) -> Litteral raise {
  match @engine.kind(sigma, cctac_whd_b(b, env, sigma, term)) {
    Prod(id, atom, ff) =>
      if @engine.is_ref_x(env, sigma, rocq_false(), ff) {
        let patts = patterns_of_constr(b, env, sigma, nrels, atom)
        LNrule(patts)
      } else {
        quantified_atom_of_constr(
          b,
          @engine.push_rel(LocalAssum(id, atom), env),
          sigma,
          nrels + 1,
          ff,
        )
      }
    App(f, [atom]) if @engine.is_ref_x(env, sigma, rocq_not(), f) => {
      let patts = patterns_of_constr(b, env, sigma, nrels, atom)
      LNrule(patts)
    }
    _ => {
      let patts = patterns_of_constr(b, env, sigma, nrels, term)
      LRule(patts)
    }
  }
}

///|
fn litteral_of_constr(
  b : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
) -> Litteral raise {
  match @engine.kind(sigma, cctac_whd_b(b, env, sigma, term)) {
    Prod(id, atom, ff) =>
      if @engine.is_ref_x(env, sigma, rocq_false(), ff) {
        match atom_of_constr(b, env, sigma, atom) {
          LEq(t, a, b) => LNeq(t, a, b)
          LOther(p) => LNother(p)
          _ => abort("Match_failure: cctac.ml litteral_of_constr")
        }
      } else {
        quantified_atom_of_constr(
          b,
          @engine.push_rel(LocalAssum(id, atom), env),
          sigma,
          1,
          ff,
        ) catch {
          e if @lib.Loc::strip(e) is @clib.NotFound =>
            LOther(decompose_term(env, sigma, term))
          e => raise e
        }
      }
    App(f, [atom]) if @engine.is_ref_x(env, sigma, rocq_not(), f) =>
      match atom_of_constr(b, env, sigma, atom) {
        LEq(t, a, b) => LNeq(t, a, b)
        LOther(p) => LNother(p)
        _ => abort("Match_failure: cctac.ml litteral_of_constr")
      }
    _ => atom_of_constr(b, env, sigma, term)
  }
}

// store all equalities from the context

///|
fn make_prb(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl : @kernel.Constr,
  depth : Int32,
  additional_terms : @list.List[@kernel.Constr],
  b : Bool,
) -> State raise {
  let state = empty(env, sigma, depth)
  let pos_hyps : Ref[@list.List[(String, ATerm)]] = Ref(@list.List([]))
  let neg_hyps : Ref[@list.List[(String, ATerm)]] = Ref(@list.List([]))
  for c in additional_terms {
    let t = decompose_term(env, sigma, c)
    ignore(add_aterm(state, t))
  }
  for decl in @engine.named_context(env) {
    let id = decl.id()
    match litteral_of_constr(b, env, sigma, decl.get_type()) {
      LEq(_t, a, b) => add_equality(state, id, a, b)
      LNeq(_t, a, b) => add_disequality(state, Hyp(Var(id)), a, b)
      LOther(ph) => {
        for x in neg_hyps.val {
          let (idn, nh) = x
          add_disequality(state, HeqnH(id, idn), ph, nh)
        }
        pos_hyps.val = pos_hyps.val.prepend((id, ph))
      }
      LNother(nh) => {
        for x in pos_hyps.val {
          let (idp, ph) = x
          add_disequality(state, HeqnH(idp, id), ph, nh)
        }
        neg_hyps.val = neg_hyps.val.prepend((id, nh))
      }
      LRule(patts) => add_quant(state, id, true, patts)
      LNrule(patts) => add_quant(state, id, false, patts)
    }
  }
  match atom_of_constr(b, env, sigma, concl) {
    LEq(_t, a, b) => add_disequality(state, Goal, a, b)
    LOther(g) =>
      for x in pos_hyps.val {
        let (idp, ph) = x
        add_disequality(state, HeqG(idp), ph, g)
      }
    _ => abort("Match_failure: cctac.ml make_prb")
  }
  state
}

// indhyps builds the array of arrays of constructor hyps for (ind largs)

///|
fn fresh_id(env : @kernel.Env, id : String) -> String {
  @engine.next_ident_away(id, env.named_context_val().ids())
}

///|
/// [app_global f args k]
fn app_global(
  f : () -> @kernel.GlobRef raise,
  args : Array[@kernel.Constr],
  k : (@kernel.Constr) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] raise {
  @engine.tcl_bind(@tactics.pf_constr_of_global(f()), fc => {
    k(@kernel.mk_app(fc, args))
  })
}

///|
/// [assert_before n c] (shadows [Tactics.assert_before])
fn cctac_assert_before(
  n : @kernel.Name,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (sigma, _) = @pretyping.type_of(env, sigma, c)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @tactics.assert_before(n, c),
    )
  })
}

///|
fn refresh_type(
  env : @kernel.Env,
  evm : @engine.EvarMap,
  ty : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  @pretyping.refresh_universes(
    status=@engine.univ_flexible,
    refreshset=true,
    Some(false),
    env,
    evm,
    ty,
  )
}

///|
fn type_and_refresh(c : @kernel.Constr) -> @engine.Tactic[@kernel.Constr] {
  @engine.Goal::enter_one(loc="cctac.ml type_and_refresh", gl => {
    let env = gl.env()
    let evm = gl.sigma()
    // XXX is get_type_of enough?
    let (evm, ty) = @pretyping.type_of(env, evm, c)
    let (evm, ty) = refresh_type(env, evm, ty)
    @engine.tcl_then(@engine.PvUnsafe::tcl_evars(evm), @engine.tcl_unit(ty))
  })
}

///|
fn type_and_refresh_(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, ty) = @pretyping.type_of(env, sigma, c)
  let (sigma, ty) = refresh_type(env, sigma, ty)
  (sigma, ty)
}

///|
fn constr_of_term(c : ATerm) -> @kernel.Constr {
  c.constr()
}

///|
fn app_global_(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ref_ : () -> @kernel.GlobRef raise,
  args : Array[@kernel.Constr],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, c) = sigma.fresh_global(env, ref_())
  @pretyping.checked_appvect(env, sigma, c, args)
}

///|
/// Assumes ⊢ typ : Sort, ⊢ lhs : typ and ⊢ rhs : typ
/// and p is a reified proof of "@eq typ lhs rhs"
fn proof_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tlr : (@kernel.Constr, @kernel.Constr, @kernel.Constr),
  p : Proof,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (typ, lhs, rhs) = tlr
  match p.p_rule {
    Ax(c) => {
      let c = constr_of_axiom(c)
      let (sigma, expected) = app_global_(env, sigma, rocq_eq, [typ, lhs, rhs])
      let sigma = @pretyping.check(env, sigma, c, expected)
      (sigma, c)
    }
    SymAx(c) => {
      let c = constr_of_axiom(c)
      let (sigma, expected) = app_global_(env, sigma, rocq_eq, [typ, rhs, lhs])
      let sigma = @pretyping.check(env, sigma, c, expected)
      app_global_(env, sigma, rocq_sym_eq, [typ, rhs, lhs, c])
    }
    Refl(t) => {
      let t = constr_of_term(t)
      app_global_(env, sigma, rocq_refl_equal, [typ, t])
    }
    Trans(p1, p2) => {
      let t1 = constr_of_term(p1.p_lhs)
      let t2 = constr_of_term(p1.p_rhs)
      let t3 = constr_of_term(p2.p_rhs)
      let (sigma, p1) = proof_term(env, sigma, (typ, t1, t2), p1)
      let (sigma, p2) = proof_term(env, sigma, (typ, t2, t3), p2)
      app_global_(env, sigma, rocq_trans_eq, [typ, t1, t2, t3, p1, p2])
    }
    Congr(p1, p2) => {
      // p1 : ⊢ f = g : forall x : A, B
      // p2 : ⊢ t = u : A
      let f = constr_of_term(p1.p_lhs)
      let g = constr_of_term(p1.p_rhs)
      let t = constr_of_term(p2.p_lhs)
      let u = constr_of_term(p2.p_rhs)
      let (sigma, funty) = type_and_refresh_(env, sigma, f)
      let (sigma, argty) = type_and_refresh_(env, sigma, t)
      let id = fresh_id(env, "f")
      let na : @kernel.BinderAnnot = {
        name: Name(id),
        relevance: @engine.ERelevance::relevant(),
      }
      let fj : @kernel.Judgment = {
        uj_val: Rel(1),
        uj_type: @engine.Vars::lift(1, funty),
      }
      let tj : @kernel.Judgment = { uj_val: t, uj_type: argty, }
      let (sigma, body) = @pretyping.judge_of_apply(
        @engine.push_rel(LocalAssum(na, funty), env),
        sigma,
        fj,
        [tj],
      )
      let appf : @kernel.Constr = Lambda(na, funty, body.uj_val)
      let (sigma, p1) = proof_term(env, sigma, (funty, f, g), p1)
      let (sigma, p2) = proof_term(env, sigma, (argty, t, u), p2)
      // lemma1 : ⊢ f t = g t : B{t}
      let (sigma, lemma1) = app_global_(env, sigma, rocq_f_equal, [
        funty, typ, appf, f, g, p1,
      ])
      // lemma2 : ⊢ g t = g u : B{t}, this only type-checks when B{t} ≡ B{u}
      let (sigma, lemma2) = app_global_(env, sigma, rocq_f_equal, [
        argty, typ, g, t, u, p2,
      ]) catch {
        e if @lib.CErrors::noncritical(e) => {
          // Fallback if ⊢ g t ≡ g u
          let sigma = @pretyping.unify_delay(
            env,
            sigma,
            @kernel.mk_app(g, [t]),
            @kernel.mk_app(g, [u]),
          ) catch {
            e2 if @lib.Loc::strip(e2) is @pretyping.UnableToUnify(_) =>
              @lib.user_err(
                @lib.str("I don't know how to handle dependent equality"),
              )
            e2 => raise e2
          }
          app_global_(env, sigma, rocq_refl_equal, [typ, @kernel.mk_app(g, [t])])
        }
        e => raise e
      }
      app_global_(env, sigma, rocq_trans_eq, [
        typ,
        @kernel.mk_app(f, [t]),
        @kernel.mk_app(g, [t]),
        @kernel.mk_app(g, [u]),
        lemma1,
        lemma2,
      ])
    }
    Inject(prf, cstr, nargs, argind) => {
      // prf : ⊢ ci v = ci w : Ind(args)
      let ti = constr_of_term(prf.p_lhs)
      let tj = constr_of_term(prf.p_rhs)
      let default = constr_of_term(p.p_lhs)
      let special : @kernel.Constr = Rel(1 + nargs - argind)
      let (sigma, argty) = type_and_refresh_(env, sigma, ti)
      let (sigma, proj) = build_projection(
        env, sigma, cstr, argind, typ, default, special, argty,
      )
      let (sigma, prf) = proof_term(env, sigma, (argty, ti, tj), prf)
      app_global_(env, sigma, rocq_f_equal, [argty, typ, proj, ti, tj, prf])
    }
  }
}

///|
fn proof_tac(
  tlr : (@kernel.Constr, @kernel.Constr, @kernel.Constr),
  p : Proof,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let (sigma, p) = proof_term(env, sigma, tlr, p)
    let ty = @pretyping.get_type_of(env, sigma, p)
    let sigma = @pretyping.check_actual_type(
      env,
      sigma,
      { uj_val: p, uj_type: ty, },
      concl,
    )
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @tactics.exact_no_check(p),
    )
  })
}

///|
fn refute_tac(
  c : @kernel.Constr,
  t1 : ATerm,
  t2 : ATerm,
  p : Proof,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let tt1 = constr_of_term(t1)
    let tt2 = constr_of_term(t2)
    let hid = @proofs.pf_get_new_id("Heq", gl)
    let false_t = @kernel.mk_app(c, [Var(hid)])
    let k = (intype : @kernel.Constr) => {
      let tacs = @list.List([
        proof_tac((intype, tt1, tt2), p),
        @tactics.simplest_elim(false_t),
      ])
      let neweq = app_global(rocq_eq, [intype, tt1, tt2], c => {
        cctac_assert_before(Name(hid), c)
      })
      @tactics.tcl_thens(neweq, tacs)
    }
    @engine.tcl_bind(type_and_refresh(tt1), k)
  })
}

///|
fn refine_exact_check(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (sigma, _) = @pretyping.type_of(env, sigma, c)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @tactics.exact_check(c),
    )
  })
}

///|
fn convert_to_goal_tac(
  c : String,
  t1 : ATerm,
  t2 : ATerm,
  p : Proof,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let tt1 = constr_of_term(t1)
    let tt2 = constr_of_term(t2)
    let k = (sort : @kernel.Constr) => {
      let e = @proofs.pf_get_new_id("e", gl)
      let x = @proofs.pf_get_new_id("X", gl)
      let identity : @kernel.Constr = Lambda(
        { name: Name(x), relevance: @engine.ERelevance::relevant(), },
        sort,
        Rel(1),
      )
      // the list is evaluated right to left, then the first argument
      let endt = app_global(
        rocq_eq_rect,
        [sort, tt1, identity, Var(c), tt2, Var(e)],
        c => refine_exact_check(c),
      )
      let tacs = @list.List([proof_tac((sort, tt1, tt2), p), endt])
      let neweq = app_global(rocq_eq, [sort, tt1, tt2], c => {
        cctac_assert_before(Name(e), c)
      })
      @tactics.tcl_thens(neweq, tacs)
    }
    @engine.tcl_bind(type_and_refresh(tt2), k)
  })
}

///|
fn convert_to_hyp_tac(
  c1 : String,
  t1 : ATerm,
  c2 : String,
  t2 : ATerm,
  p : Proof,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let tt2 = constr_of_term(t2)
    let h = @proofs.pf_get_new_id("H", gl)
    let false_t = @kernel.mk_app(Var(c2), [Var(h)])
    @tactics.tcl_thens(
      cctac_assert_before(Name(h), tt2),
      @list.List([
        convert_to_goal_tac(c1, t1, t2, p),
        @tactics.simplest_elim(false_t),
      ]),
    )
  })
}

///|
/// Essentially [assert (Heq : lhs = rhs) by proof_tac p; discriminate Heq]
fn discriminate_tac(_cstru : CcConstructor, p : Proof) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let lhs = constr_of_term(p.p_lhs)
    let rhs = constr_of_term(p.p_rhs)
    let env = gl.env()
    let evm = gl.sigma()
    let (evm, intype) = @pretyping.type_of(env, evm, lhs)
    let (evm, intype) = refresh_type(env, evm, intype)
    let hid = @proofs.pf_get_new_id("Heq", gl)
    let tacs = @list.List([
      proof_tac((intype, lhs, rhs), p),
      @tactics.discr_hyp(hid),
    ])
    let neweq = app_global(rocq_eq, [intype, lhs, rhs], c => {
      cctac_assert_before(Name(hid), c)
    })
    @tactics.tcl_then(
      @engine.PvUnsafe::tcl_evars(evm),
      @tactics.tcl_thens(neweq, tacs),
    )
  })
}

///|
let cctac_no_avoid : (@engine.Generator[@engine.Fresh], @engine.Fresh)? = None

///|
/// [pr_missing (c, missing)] of [cc_tactic]
fn cctac_pr_missing(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hole : @lib.DAst[@pretyping.GlobConstrR],
  cm : (@kernel.Constr, Int32),
) -> @lib.Pp raise {
  let (c, missing) = cm
  let flags = @pretyping.DetypeFlags::current()
  let c = @pretyping.detype(Now, flags~, avoid?=cctac_no_avoid, env, sigma, c)
  let holes = @list.List(Array::make(missing, hole))
  @printing.pr_glob_constr_env(
    env,
    sigma,
    @lib.DAst::make(@pretyping.GlobConstrR::GApp(c, holes)),
  )
}

///|
/// [failed_msg b]
fn cctac_failed(b : Bool) -> String {
  if b {
    "simple congruence failed"
  } else {
    "congruence failed"
  }
}

///|
/// The tactic proving the goal from the explanation [reason] (the first
/// argument of [tclORELSE] in [cc_tactic]).
fn cc_tactic_solve(
  gl : @engine.Goal,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  uf : Forest,
  reason : Explanation,
) -> @engine.Tactic[Unit] raise {
  debug_congruence(() => @lib.str("Goal solved, generating proof ..."))
  match reason {
    Discrimination((i, ipac, j, jpac)) => {
      let p = build_proof(env, sigma, uf, Discr(i, ipac, j, jpac))
      let cstr = get_constructor_info(uf, ipac.cnode).ci_constr
      discriminate_tac(cstr, p)
    }
    Incomplete(terms_to_complete) => {
      let env = gl.env()
      let hole = @lib.DAst::make(@pretyping.GlobConstrR::GHole(GInternalHole))
      // [prlist_with_sep (fun () -> str ")" ++ spc () ++ str "(") pr_missing]
      let mut missing = @lib.mt()
      let mut first = true
      for x in terms_to_complete {
        let d = cctac_pr_missing(env, sigma, hole, x)
        if first {
          missing = d
          first = false
        } else {
          missing = missing + (@lib.str(")") + @lib.spc() + @lib.str("(")) + d
        }
      }
      let msg = @lib.str(
          "Goal is solvable by congruence but some arguments are missing.",
        ) +
        @lib.fnl() +
        @lib.str("  Try ") +
        @lib.hov(
          8,
          @lib.str("\"congruence with (") + missing + @lib.str(")\","),
        ) +
        @lib.fnl() +
        @lib.str("  replacing metavariables by arbitrary terms")
      @tactics.tcl_fail(msg)
    }
    Contradiction(dis) => {
      let env = gl.env()
      let p = build_proof(env, sigma, uf, Prove(dis.lhs, dis.rhs))
      let ta = aterm(uf, dis.lhs)
      let tb = aterm(uf, dis.rhs)
      match dis.rule {
        Goal => {
          let lhs = constr_of_term(ta)
          let rhs = constr_of_term(tb)
          let (sigma, typ) = type_and_refresh_(env, sigma, lhs)
          @engine.tcl_then(
            @engine.PvUnsafe::tcl_evars(sigma),
            proof_tac((typ, lhs, rhs), p),
          )
        }
        Hyp(id) => refute_tac(id, ta, tb, p)
        HeqG(id) => convert_to_goal_tac(id, ta, tb, p)
        HeqnH(ida, idb) => convert_to_hyp_tac(ida, ta, idb, tb, p)
      }
    }
  }
}

// wrap everything

///|
fn cc_tactic(
  depth : Int32,
  additional_terms : @list.List[@kernel.Constr],
  b : Bool,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    @library.check_required_library(@library.logic_module_name)
    debug_congruence(() => @lib.str("Reading goal ..."))
    let state = make_prb(env, sigma, concl, depth, additional_terms, b)
    debug_congruence(() => @lib.str("Problem built, solving ..."))
    let sol = execute(true, state)
    debug_congruence(() => @lib.str("Computation completed."))
    let uf = forest(state)
    match sol {
      None => @tactics.tcl_fail(@lib.str(cctac_failed(b)))
      Some(reason) =>
        @engine.tcl_orelse(cc_tactic_solve(gl, env, sigma, uf, reason), e => {
          match @lib.Loc::strip(e) {
            @tactics.NotConvertible(_) =>
              @tactics.tcl_fail(
                @lib.str(cctac_failed(b)) +
                @lib.str(" (cannot build a well-typed proof)"),
              )
            _ => @engine.tcl_zero(e)
          }
        })
    }
  })
}

///|
fn cctac_id(t : @kernel.Constr) -> @kernel.Constr {
  Lambda(
    { name: Anonymous, relevance: @engine.ERelevance::relevant(), },
    t,
    Rel(1),
  )
}

///|
/// convertible to (not False) -> P -> not P
fn mk_neg_ty(
  ff : @kernel.Constr,
  t : @kernel.Constr,
  nt : @kernel.Constr,
) -> @kernel.Constr {
  @engine.mk_arrow_r(@engine.mk_arrow_r(ff, ff), @engine.mk_arrow_r(t, nt))
}

///|
/// proof of ((not False) -> P -> not P) -> not P
fn mk_neg_tm(
  ff : @kernel.Constr,
  t : @kernel.Constr,
  nt : @kernel.Constr,
) -> @kernel.Constr {
  Lambda(
    { name: Anonymous, relevance: @engine.ERelevance::relevant(), },
    mk_neg_ty(ff, t, nt),
    Lambda(
      { name: Anonymous, relevance: @engine.ERelevance::relevant(), },
      t,
      @kernel.mk_app(Rel(2), [cctac_id(ff), Rel(1), Rel(1)]),
    ),
  )
}

///|
/// for [simple congruence] process conclusion (not P)
fn negative_concl_introf() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let concl = gl.concl()
    let nt = cctac_whd(env, sigma, concl)
    let k = @engine.kind(sigma, nt)
    // the guards are evaluated in order; [rocq_False ()] / [rocq_not ()]
    // raise when they are evaluated
    if k is Prod(_, _, ff) && @engine.is_ref_x(env, sigma, rocq_false(), ff) {
      return @tactics.introf()
    }
    if k is App(f, [t]) && @engine.is_ref_x(env, sigma, rocq_not(), f) {
      return @engine.tcl_bind(@tactics.pf_constr_of_global(rocq_false()), ff => {
        @engine.tcl_bind(
          @proofs.refine(typecheck=true, sigma => {
            let (sigma, e) = @engine.new_evar(env, sigma, mk_neg_ty(ff, t, nt))
            (sigma, @kernel.mk_app(mk_neg_tm(ff, t, nt), [e]))
          }),
          _ => @engine.tcl_bind(@tactics.intro(), _ => @tactics.intro()),
        )
      })
    }
    @tactics.tcl_idtac()
  })
}

///|
/// [congruence_tac depth l]
pub fn congruence_tac(
  depth : Int32?,
  l : @list.List[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  let depth = match depth {
    Some(d) => d
    None => 1000
  }
  @tactics.tcl_then(
    @tactics.tcl_repeat(
      @tactics.tcl_first(
        @list.List([
          @tactics.intro(),
          @tactics.tcl_then(whd_in_concl(), @tactics.intro()),
        ]),
      ),
    ),
    cc_tactic(depth, l, false),
  )
}

///|
/// [simple_congruence_tac depth l]
pub fn simple_congruence_tac(
  depth : Int32?,
  l : @list.List[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  let depth = match depth {
    Some(d) => d
    None => 1000
  }
  @tactics.tcl_thenlist(
    @list.List([
      @tactics.tcl_repeat(@tactics.intro()),
      negative_concl_introf(),
      cc_tactic(depth, l, true),
    ]),
  )
}

// Beware: reflexivity = constructor 1 = apply refl_equal
// might be slow now, let's rather do something equivalent
// to a "simple apply refl_equal"

// The [f_equal] tactic.
//
// It mimics the use of lemmas [f_equal], [f_equal2], etc.
// This isn't particularly related with congruence, apart from
// the fact that congruence is called internally.

///|
fn mk_eq(
  f : () -> @kernel.GlobRef raise,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
  k : (@kernel.Constr) -> @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] raise {
  @engine.tcl_bind(@tactics.pf_constr_of_global(f()), fc => {
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let (sigma, ty) = @pretyping.type_of(env, sigma, c1)
      let (sigma, ty) = @pretyping.refresh_universes(
        Some(false),
        env,
        sigma,
        ty,
      )
      let term = @kernel.mk_app(fc, [ty, c1, c2])
      let (sigma, _) = @pretyping.type_of(env, sigma, term)
      @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), k(term))
    })
  })
}

///|
/// [cut_eq c1 c2] of [f_equal]
fn f_equal_cut_eq(
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> @engine.Tactic[Unit] raise {
  let tacs = @list.List([
    @engine.tcl_unit(()),
    @tactics.tcl_try(app_global(rocq_refl_equal, [], c => @tactics.apply(c))),
  ])
  @tactics.tcl_thens(mk_eq(rocq_eq, c1, c2, c => @tactics.cut(c)), tacs)
}

///|
/// [cuts i] of [f_equal]
fn f_equal_cuts(
  v : Array[@kernel.Constr],
  v_ : Array[@kernel.Constr],
  i : Int32,
) -> @engine.Tactic[Unit] raise {
  if i < 0 {
    @tactics.tcl_try(congruence_tac(None, @list.List([])))
  } else {
    let rest = f_equal_cuts(v, v_, i - 1)
    @tactics.tcl_thenfirst(f_equal_cut_eq(v[i], v_[i]), rest)
  }
}

///|
/// [f_equal]
pub fn f_equal() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let concl = gl.concl()
    let env = gl.env()
    let sigma = gl.sigma()
    let tac = match @engine.kind(sigma, concl) {
      App(r, [_, t, t_]) if @engine.is_ref_x(env, sigma, rocq_eq(), r) =>
        match (@engine.kind(sigma, t), @engine.kind(sigma, t_)) {
          (App(_f, v), App(_f_, v_)) if v.length() == v_.length() =>
            f_equal_cuts(v, v_, v.length() - 1)
          _ => @engine.tcl_unit(())
        }
      _ => @engine.tcl_unit(())
    }
    @engine.tcl_orelse(tac, e => {
      match @lib.Loc::strip(e) {
        @pretyping.PretypeError(_) | @kernel.TypeError(_) =>
          @engine.tcl_unit(())
        _ => @engine.tcl_zero(e)
      }
    })
  })
}
