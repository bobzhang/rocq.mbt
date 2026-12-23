// Port of the second half of kernel/cClosure.ml: rewrite rule matching
// (module RedPattern) and the reduction machine (knr / kni / knit).
//
// The OCaml code is polymorphic in its return type through the GADT
// [_ depth]: with [Nil No] it returns [fconstr * stack], with [Nil Yes] an
// option of it. Here the machine returns [(FConstr, Stack)?]; the [No]
// mode never returns [None]. The functions of the machine return their tail
// call as a [Kn] step, run by [kn_run] (see [Kn]).

///|
/// Partial_subst.t, specialised to the closure machine.
priv struct PSubst {
  terms : Array[(Int32, FConstr)?]
  quals : Array[Quality?]
  univs : Array[Level?]
}

///|
fn psubst_make(n : (Int32, Int32, Int32)) -> PSubst {
  {
    terms: Array::make(n.0, None),
    quals: Array::make(n.1, None),
    univs: Array::make(n.2, None),
  }
}

///|
fn[A] write_once(a : Array[A?], i : Int32, v : A) -> Array[A?] {
  guard a[i] is None else { abort("WriteOnceArray: already set") }
  let a = a.copy()
  a[i] = Some(v)
  a
}

///|
fn PSubst::add_term(self : PSubst, i : Int32, t : (Int32, FConstr)) -> PSubst {
  { ..self, terms: write_once(self.terms, i - 1, t), }
}

///|
fn PSubst::maybe_add_quality(self : PSubst, io : Int32?, q : Quality) -> PSubst {
  match io {
    None => self
    Some(i) => { ..self, quals: write_once(self.quals, i, q), }
  }
}

///|
fn PSubst::maybe_add_univ(self : PSubst, io : Int32?, u : Level) -> PSubst {
  match io {
    None => self
    Some(i) => { ..self, univs: write_once(self.univs, i, u), }
  }
}

///|
fn[A] unwrap_all(a : Array[A?]) -> Array[A] {
  a.map(x => {
    match x {
      Some(v) => v
      None => abort("Partial_subst.to_arrays: missing value")
    }
  })
}

///|
/// Sorts.Quality.pattern_match
fn quality_pattern_match(
  ps : QualityPattern,
  q : Quality,
  s : PSubst,
) -> PSubst? {
  match (ps, q) {
    (PQConstant(qc), QConstant(qc2)) => if qc == qc2 { Some(s) } else { None }
    (PQGlobal(qg), QGlobal(qg2)) => if qg == qg2 { Some(s) } else { None }
    (PQVar(qio), q) => Some(s.maybe_add_quality(qio, q))
    _ => None
  }
}

///|
fn extract_level(u : Universe) -> Level {
  match u.level() {
    Some(l) => l
    None => abort("Tried to extract level of an algebraic universe")
  }
}

///|
fn extract_sort_level(s : Sort) -> Level {
  match s {
    Type(u) | GSort(_, u) | VSort(_, u) => extract_level(u)
    Prop | SProp | Set => Level::set()
  }
}

///|
/// Sorts.pattern_match
fn sort_pattern_match(ps : SortPattern, s : Sort, qs : PSubst) -> PSubst? {
  match (ps, s) {
    (PSProp, Prop) => Some(qs)
    (PSSProp, SProp) => Some(qs)
    (PSSet, Set) => Some(qs)
    (PSType(uio), Set) => Some(qs.maybe_add_univ(uio, Level::set()))
    (PSType(uio), Type(u)) => Some(qs.maybe_add_univ(uio, extract_level(u)))
    (PSGlobal(qg, uio), GSort(qg2, u)) =>
      if qg == qg2 {
        Some(qs.maybe_add_univ(uio, extract_level(u)))
      } else {
        None
      }
    (PSQSort(qio, uio), s) =>
      Some(
        qs
        .maybe_add_quality(qio, s.quality())
        .maybe_add_univ(uio, extract_sort_level(s)),
      )
    _ => None
  }
}

///|
/// UVars.Instance.pattern_match
fn instance_pattern_match(
  mask : InstanceMask,
  u : Instance,
  s : PSubst,
) -> PSubst? {
  let mut s = s
  for i, m in mask.univs {
    s = s.maybe_add_univ(m, u.univs[i])
  }
  for i, m in mask.quals {
    match quality_pattern_match(m, u.quals[i], s) {
      Some(s2) => s = s2
      None => return None
    }
  }
  Some(s)
}

///|
priv struct PartialSubst {
  subst : PSubst
  rhs : Constr
}

///|
priv enum SubstStatus {
  Dead
  Live(PartialSubst)
}

///|
priv enum Status[A] {
  Check(A)
  Ignore
}

///|
fn[A] split_status_array(n : Int32, s : Status[Array[A]]) -> Array[Status[A]] {
  match s {
    Check(a) => {
      guard a.length() == n else { abort("Status.split_array") }
      a.map(x => Check(x))
    }
    Ignore => Array::make(n, Ignore)
  }
}

///|
/// [transpose(n, a)] where every [a[i]] has length [n].
fn[A] transpose(n : Int32, a : Array[Array[A]]) -> Array[Array[A]] {
  Array::makei(n, j => a.map(row => row[j]))
}

///|
priv enum Next {
  Continue(State)
  Return(Bool, FConstr, Stack)
}

///|
priv enum State {
  LocStart(Array[Status[@list.List[PatternElimination]]], Int32, Stack, Next)
  LocArg(Array[Status[PatternArgument]], Int32, FConstr, State)
}

///|
priv struct ResumeState {
  states : Array[SubstStatus]
  depth : Int32
  patterns : Array[Status[HeadElimination]]
  next : State
}

///|
/// RedPattern.depth: [PNil(yes)] is the bottom of the matching stack.
priv enum PatState {
  PNil(Bool)
  PCons(ResumeState, PatState)
}

///|
fn[E] extract_or_kill(
  filter : (E, PartialSubst) -> PartialSubst?,
  a : Array[Status[E]],
  status : Array[SubstStatus],
) -> Array[SubstStatus] {
  Array::makei(a.length(), i => {
    match (a[i], status[i]) {
      (Ignore, s) => s
      (_, Dead) => Dead
      (Check(e), Live(s)) =>
        match filter(e, s) {
          None => Dead
          Some(s) => Live(s)
        }
    }
  })
}

///|
fn[E, R] extract_or_kill2(
  filter : (E, PartialSubst) -> (R, PartialSubst)?,
  a : Array[Status[E]],
  status : Array[SubstStatus],
) -> (Array[Status[R]], Array[SubstStatus]) {
  let rs = []
  let ss = []
  for i in 0..<a.length() {
    match (a[i], status[i]) {
      (Ignore, s) => {
        rs.push(Ignore)
        ss.push(s)
      }
      (_, Dead) => {
        rs.push(Ignore)
        ss.push(Dead)
      }
      (Check(e), Live(s)) =>
        match filter(e, s) {
          None => {
            rs.push(Ignore)
            ss.push(Dead)
          }
          Some((p, s)) => {
            rs.push(Check(p))
            ss.push(Live(s))
          }
        }
    }
  }
  (rs, ss)
}

///|
fn[A, B] status_split2(
  a : Array[Status[(A, B)]],
) -> (Array[Status[A]], Array[Status[B]]) {
  (
    a.map(x => {
      match x {
        Check(p) => Check(p.0)
        Ignore => Ignore
      }
    }),
    a.map(x => {
      match x {
        Check(p) => Check(p.1)
        Ignore => Ignore
      }
    }),
  )
}

///|
fn[A, B, C] status_split3(
  a : Array[Status[(A, B, C)]],
) -> (Array[Status[A]], Array[Status[B]], Array[Status[C]]) {
  (
    a.map(x => {
      match x {
        Check(p) => Check(p.0)
        Ignore => Ignore
      }
    }),
    a.map(x => {
      match x {
        Check(p) => Check(p.1)
        Ignore => Ignore
      }
    }),
    a.map(x => {
      match x {
        Check(p) => Check(p.2)
        Ignore => Ignore
      }
    }),
  )
}

///|
fn all_dead(states : Array[SubstStatus]) -> Bool {
  states.iter().all(s => s is Dead)
}

///|
fn match_main(
  info : ClosInfos,
  tab : ClosTab,
  pat_state : PatState,
  states : Array[SubstStatus],
  loc : State,
) -> Kn {
  if all_dead(states) {
    return match_kill(pat_state, loc)
  }
  match loc {
    LocStart(elims, depth, stack, Return(_, _, _) as next) => {
      let mut found = None
      for i in 0..<states.length() {
        match (states[i], elims[i]) {
          (Live(s), Check(Empty)) => {
            found = Some(s)
            break
          }
          _ => ()
        }
      }
      match found {
        Some({ subst, rhs, }) => {
          let terms = unwrap_all(subst.terms)
          let mut s : Subs[SubsContent] = subs_id(0)
          for i = terms.length() - 1; i >= 0; i = i - 1 {
            let (n, v) = terms[i]
            s = subs_cons(HigherOrder(n, v), s)
          }
          let usubst : Instance = {
            quals: unwrap_all(subst.quals),
            univs: unwrap_all(subst.univs),
          }
          let m2 = mk_clos({ subs: s, univs: usubst, }, rhs)
          match pat_state {
            PNil(true) => KnDone(Some((m2, stack)))
            _ => KnI(pat_state, m2, stack)
          }
        }
        None =>
          match_elim(info, tab, pat_state, next, depth, states, elims, stack)
      }
    }
    LocArg(patterns, depth, arg, next) =>
      match_arg(info, tab, pat_state, next, depth, states, patterns, arg)
    LocStart(elims, depth, stack, next) =>
      match_elim(info, tab, pat_state, next, depth, states, elims, stack)
  }
}

///|
fn match_kill(pat_state : PatState, loc : State) -> Kn {
  match loc {
    LocArg(_, _, _, next) => match_kill(pat_state, next)
    LocStart(_, _, _, Continue(next)) => match_kill(pat_state, next)
    LocStart(_, _, _, Return(b, m, stk)) => try_unfoldfix(pat_state, b, m, stk)
  }
}

///|
fn match_endstack(
  info : ClosInfos,
  tab : ClosTab,
  pat_state : PatState,
  states : Array[SubstStatus],
  next : Next,
) -> Kn {
  match next {
    Continue(next) => match_main(info, tab, pat_state, states, next)
    Return(b, m, stk) => {
      guard! all_dead(states)
      try_unfoldfix(pat_state, b, m, stk)
    }
  }
}

///|
fn try_unfoldfix(
  pat_state : PatState,
  b : Bool,
  m : FConstr,
  stk : Stack,
) -> Kn {
  if !b {
    return KnRet(pat_state, true, m, stk)
  }
  let (rarg, stack) = strip_update_shift_absorb_app(m, stk)
  match stack {
    More(Zfix(fx, par), tail=s) => {
      let stk2 = par.concat(append_stack([rarg], s))
      let (fxe, fxbd) = contract_fix_vect(fx.term)
      KnIt(pat_state, fxe, fxbd, stk2)
    }
    _ => KnRet(pat_state, true, m, stk)
  }
}

///|
fn match_elim(
  info : ClosInfos,
  tab : ClosTab,
  pat_state : PatState,
  next : Next,
  depth : Int32,
  states : Array[SubstStatus],
  elims : Array[Status[@list.List[PatternElimination]]],
  stk : Stack,
) -> Kn {
  match stk {
    More(Zapp(args), tail=s) => {
      let (pargselims, states) = extract_or_kill2(
        (es : @list.List[PatternElimination], subst : PartialSubst) => {
          match es {
            More(PEApp(pargs), tail=es) => Some(((pargs, es), subst))
            _ => None
          }
        },
        elims,
        states,
      )
      let na = args.length()
      let mut np = na
      for x in pargselims {
        if x is Check((pargs, _)) && pargs.length() < np {
          np = pargs.length()
        }
      }
      let (r3, states) = extract_or_kill2(
        (
          pe : (Array[PatternArgument], @list.List[PatternElimination]),
          subst : PartialSubst,
        ) => {
          let (pargs, elims) = pe
          if pargs.length() == np {
            Some(((pargs, elims), subst))
          } else {
            let fst = pargs[0:np].to_owned()
            let lst = pargs[np:].to_owned()
            Some(((fst, elims.prepend(PEApp(lst))), subst))
          }
        },
        pargselims,
        states,
      )
      let (pargs, elims) = status_split2(r3)
      let rest = args[np:].to_owned()
      let args = args[0:np].to_owned()
      let stack = if rest.length() > 0 { s.prepend(Zapp(rest)) } else { s }
      let mut loc = LocStart(elims, depth, stack, next)
      let cols = transpose(np, pargs.map(p => split_status_array(np, p)))
      for i = np - 1; i >= 0; i = i - 1 {
        loc = LocArg(cols[i], depth, args[i], loc)
      }
      match_main(info, tab, pat_state, states, loc)
    }
    More(ZcaseT(ci, u, pms, ret, brs, e), tail=s) => {
      let (r, states) = extract_or_kill2(
        (es : @list.List[PatternElimination], subst : PartialSubst) => {
          match es {
            More(PECase(pind, pret, pbrs), tail=es) =>
              if pind != ci.ind {
                None
              } else {
                Some(((pret, pbrs, es), subst))
              }
            _ => None
          }
        },
        elims,
        states,
      )
      let (prets, pbrss, elims) = status_split3(r)
      let env = info.env()
      let mib = env.lookup_mind(ci.ind.mind)
      let mip = mib.mind_packets[ci.ind.idx]
      let ind_subst = inductive_subst(mib, u, pms.map(p => mk_clos(e, p)))
      let mut loc = LocStart(elims, depth, s, next)
      let nbrs = brs.length()
      let cols = transpose(nbrs, pbrss.map(p => split_status_array(nbrs, p)))
      for i = nbrs - 1; i >= 0; i = i - 1 {
        let br = brs[i]
        let (brdepth, br_e) = if mip.mind_consnrealdecls[i] ==
          mip.mind_consnrealargs[i] {
          let brdepth = br.names.length()
          (brdepth, usubs_liftn(brdepth, e))
        } else {
          let ctx = mip.mind_nf_lc[i].0.firstn(mip.mind_consnrealdecls[i])
          esubst_of_context(ctx.decls.map(d => d.get_value()), ind_subst, e)
        }
        loc = LocArg(cols[i], brdepth + depth, mk_clos(br_e, br.body), loc)
      }
      let (pdepth, pred_e) = if mip.mind_nrealargs == mip.mind_nrealdecls {
        let pdepth = ret.names.length()
        (pdepth, usubs_liftn(pdepth, e))
      } else {
        let ctx = mip.mind_arity_ctxt.firstn(mip.mind_nrealdecls)
        let ctx = ctx.decls.map(d => d.get_value()).prepend(None)
        esubst_of_context(ctx, ind_subst, e)
      }
      let loc = LocArg(prets, pdepth + depth, mk_clos(pred_e, ret.body), loc)
      match_main(info, tab, pat_state, states, loc)
    }
    More(Zproj(proj2, _), tail=s) => {
      let (elims, states) = extract_or_kill2(
        (es : @list.List[PatternElimination], subst : PartialSubst) => {
          match es {
            More(PEProj(proj), tail=es) =>
              if proj != proj2 {
                None
              } else {
                Some((es, subst))
              }
            _ => None
          }
        },
        elims,
        states,
      )
      let loc = LocStart(elims, depth, s, next)
      match_main(info, tab, pat_state, states, loc)
    }
    More(Zfix(_, _) | Zprimitive(_, _, _, _), tail=_) => {
      let states = extract_or_kill((_, _) => None, elims, states)
      match_endstack(info, tab, pat_state, states, next)
    }
    More(Zshift(_) | Zupdate(_), tail=_) => abort("match_elim")
    Empty => {
      let states = extract_or_kill(
        (es : @list.List[PatternElimination], subst : PartialSubst) => {
          if es.is_empty() {
            Some(subst)
          } else {
            None
          }
        },
        elims,
        states,
      )
      match_endstack(info, tab, pat_state, states, next)
    }
  }
}

///|
fn match_arg(
  info : ClosInfos,
  tab : ClosTab,
  pat_state : PatState,
  next : State,
  depth : Int32,
  states : Array[SubstStatus],
  patterns : Array[Status[PatternArgument]],
  t : FConstr,
) -> Kn {
  let mut match_deeper = false
  let pats : Array[Status[HeadElimination]] = []
  let sts = []
  for i in 0..<states.length() {
    match (states[i], patterns[i]) {
      (Dead, _) => {
        pats.push(Ignore)
        sts.push(Dead)
      }
      (Live(_) as st, Ignore) => {
        pats.push(Ignore)
        sts.push(st)
      }
      (Live(ps), Check(EHole(k))) => {
        pats.push(Ignore)
        sts.push(Live({ ..ps, subst: ps.subst.add_term(k, (depth, t)), }))
      }
      (Live(_) as st, Check(EHoleIgnored)) => {
        pats.push(Ignore)
        sts.push(st)
      }
      (Live(_) as st, Check(ERigid(p))) => {
        match_deeper = true
        pats.push(Check(p))
        sts.push(st)
      }
    }
  }
  if match_deeper {
    let pat_state = PCons(
      { states: sts, depth, patterns: pats, next, },
      pat_state,
    )
    KnI(pat_state, t, empty_stack)
  } else {
    match_main(info, tab, pat_state, sts, next)
  }
}

///|
fn head_elims(h : HeadElimination) -> @list.List[PatternElimination] {
  @list.List(h.elims)
}

///|
fn match_head(
  info : ClosInfos,
  tab : ClosTab,
  pat_state : PatState,
  next : State,
  depth : Int32,
  states : Array[SubstStatus],
  patterns : Array[Status[HeadElimination]],
  t : FConstr,
  stack : Stack,
) -> Kn {
  fn simple(
    filter : (HeadPattern, PartialSubst) -> PartialSubst?,
    stack : Stack,
  ) -> Kn {
    let (elims, states) = extract_or_kill2(
      (h : HeadElimination, ps) => {
        match filter(h.head, ps) {
          Some(ps) => Some((head_elims(h), ps))
          None => None
        }
      },
      patterns,
      states,
    )
    let loc = LocStart(elims, depth, stack, Continue(next))
    match_main(info, tab, pat_state, states, loc)
  }

  fn with_instance(
    ps : PartialSubst,
    pu : InstanceMask,
    u : Instance,
  ) -> PartialSubst? {
    match instance_pattern_match(pu, u, ps.subst) {
      Some(subst) => Some({ ..ps, subst, })
      None => None
    }
  }

  match t.term {
    FInd(ind2, u) =>
      simple(
        (h, ps) => {
          match h {
            PHInd(ind, pu) =>
              if ind != ind2 {
                None
              } else {
                with_instance(ps, pu, u)
              }
            _ => None
          }
        },
        stack,
      )
    FConstruct(c2, u, args) =>
      simple(
        (h, ps) => {
          match h {
            PHConstr(c, pu) =>
              if c != c2 {
                None
              } else {
                with_instance(ps, pu, u)
              }
            _ => None
          }
        },
        append_stack(args, stack),
      )
    FAtom(Sort(s)) =>
      simple(
        (h, ps) => {
          match h {
            PHSort(sp) =>
              match sort_pattern_match(sp, s, ps.subst) {
                Some(subst) => Some({ ..ps, subst, })
                None => None
              }
            _ => None
          }
        },
        stack,
      )
    FAtom(Meta(_)) => simple((_, _) => None, stack)
    FAtom(_) => abort("match_head: atom")
    FFlex(ConstKey(c2, u)) =>
      simple(
        (h, ps) => {
          match h {
            PHSymbol(c, pu) =>
              if c != c2 {
                None
              } else {
                with_instance(ps, pu, u)
              }
            _ => None
          }
        },
        stack,
      )
    FRel(n) =>
      simple(
        (h, ps) => {
          match h {
            PHRel(n2) => if n == n2 { Some(ps) } else { None }
            _ => None
          }
        },
        stack,
      )
    FInt(i2) =>
      simple(
        (h, ps) => {
          match h {
            PHInt(i) => if i == i2 { Some(ps) } else { None }
            _ => None
          }
        },
        stack,
      )
    FFloat(f2) =>
      simple(
        (h, ps) => {
          match h {
            PHFloat(f) => if float64_equal(f, f2) { Some(ps) } else { None }
            _ => None
          }
        },
        stack,
      )
    FString(s2) =>
      simple(
        (h, ps) => {
          match h {
            PHString(s) => if s == s2 { Some(ps) } else { None }
            _ => None
          }
        },
        stack,
      )
    FProd(_, ty, body, e) => {
      let (r, states) = extract_or_kill2(
        (h : HeadElimination, ps) => {
          match h.head {
            PHProd(ptys, pbod) => {
              let n = ptys.length()
              guard! n > 0
              if n == 1 {
                Some(((ptys[0], pbod, head_elims(h)), ps))
              } else {
                let rem = ptys[1:].to_owned()
                Some(
                  (
                    (
                      ptys[0],
                      ERigid({ head: PHProd(rem, pbod), elims: [], }),
                      head_elims(h),
                    ),
                    ps,
                  ),
                )
              }
            }
            _ => None
          }
        },
        patterns,
        states,
      )
      let (pty, pbody, elims) = status_split3(r)
      let loc = LocStart(elims, depth, stack, Continue(next))
      let loc = LocArg(pbody, 1 + depth, mk_clos(usubs_lift(e), body), loc)
      let loc = LocArg(pty, depth, ty, loc)
      match_main(info, tab, pat_state, states, loc)
    }
    FLambda(na, ntys, body, e) => {
      let (tysbodyelims, states) = extract_or_kill2(
        (h : HeadElimination, ps) => {
          match h.head {
            PHLambda(ptys, pbod) if ptys.length() <= na =>
              Some(((ptys, pbod, head_elims(h)), ps))
            _ => None
          }
        },
        patterns,
        states,
      )
      let mut na = na
      for x in tysbodyelims {
        if x is Check((p1, _, _)) && p1.length() < na {
          na = p1.length()
        }
      }
      guard! na > 0
      let na = na
      let (r, states) = extract_or_kill2(
        (
          x : (
            Array[PatternArgument],
            HeadElimination,
            @list.List[PatternElimination],
          ),
          ps : PartialSubst,
        ) => {
          let (ptys, pbod, elims) = x
          if ptys.length() == na {
            Some(((ptys, ERigid(pbod), elims), ps))
          } else {
            let fst = ptys[0:na].to_owned()
            let lst = ptys[na:].to_owned()
            Some(
              (
                (fst, ERigid({ head: PHLambda(lst, pbod), elims: [], }), elims),
                ps,
              ),
            )
          }
        },
        tysbodyelims,
        states,
      )
      let (ptys, pbody, elims) = status_split3(r)
      let ntys_a = ntys.to_array()
      let tys2 = @list.List(ntys_a[na:].to_owned())
      let body = compose_lam(tys2.rev(), body)
      let tys = Array::makei(na, n => {
        (n, mk_clos(usubs_liftn(n, e), ntys_a[n].1))
      })
      let mut loc = LocStart(elims, depth, stack, Continue(next))
      loc = LocArg(
        pbody,
        tys.length() + depth,
        mk_clos(usubs_liftn(na, e), body),
        loc,
      )
      let cols = transpose(na, ptys.map(p => split_status_array(na, p)))
      for i = na - 1; i >= 0; i = i - 1 {
        let (ldepth, arg) = tys[i]
        loc = LocArg(cols[i], ldepth + depth, arg, loc)
      }
      match_main(info, tab, pat_state, states, loc)
    }
    FFlex(VarKey(_) | RelKey(_))
    | FIrrelevant
    | FLetIn(_, _, _, _, _)
    | FEvar(_, _, _, _)
    | FCaseInvert(_, _, _, _, _, _, _, _)
    | FFix(_, _)
    | FCoFix(_, _)
    | FProj(_, _, _)
    | FArray(_, _, _, _) => {
      let states = extract_or_kill((_, _) => None, patterns, states)
      match_main(info, tab, pat_state, states, next)
    }
    FLOCKED
    | FCLOS(_, _)
    | FApp(_, _)
    | FCaseT(_, _, _, _, _, _, _)
    | FLIFT(_, _) => abort("match_head")
  }
}

///|
fn match_symbol(
  info : ClosInfos,
  tab : ClosTab,
  pat_state : PatState,
  fl : TableKey,
  u : Instance,
  b : Bool,
  rules : Array[MachineRewriteRule],
  stk : Stack,
) -> Kn {
  let unfold_fix = b && info.i_flags.set(fFIX)
  let states = []
  let elims = []
  for r in rules {
    let (pu, es) = r.lhs_pat
    match instance_pattern_match(pu, u, psubst_make(r.nvars)) {
      Some(subst) => {
        states.push(Live({ subst, rhs: r.rhs, }))
        elims.push(Check(@list.List(es)))
      }
      None => {
        states.push(Dead)
        elims.push(Ignore)
      }
    }
  }
  let m = { mark: Red, term: FFlex(fl), }
  let (_, stack) = strip_update_shift(m, stk)
  let loc = LocStart(elims, 0, stack, Return(unfold_fix, m, stack))
  match_main(info, tab, pat_state, states, loc)
}

///|
/// The conversion function used for case inversion; set by the conversion
/// module (CClosure.set_conv).
let conv_ref : Ref[(ClosInfos, ClosTab, FConstr, FConstr) -> Bool raise] = {
  val: (_, _, _, _) => abort("CClosure.conv not set"),
}

///|
pub fn set_conv(
  f : (ClosInfos, ClosTab, FConstr, FConstr) -> Bool raise,
) -> Unit {
  conv_ref.val = f
}

///|
fn knr(
  info : ClosInfos,
  tab : ClosTab,
  pat_state : PatState,
  m : FConstr,
  stk : Stack,
) -> Kn raise {
  let flags = info.i_flags
  match m.term {
    FLambda(n, tys, f, e) if flags.set(fBETA) =>
      match get_args(n, tys, f, e, stk) {
        (ArgsSubst(e2), s) => KnIt(pat_state, e2, f, s)
        (ArgsLam(lam), s) => knr_ret(info, tab, pat_state, false, lam, s)
      }
    FFlex(fl) if flags.set(fDELTA) =>
      match tab.lookup(info, fl) {
        TDef(v, _) => KnI(pat_state, v, stk)
        TPrimitive(op) =>
          if check_native_args(op, stk) {
            let c = match fl {
              ConstKey(c, u) => (c, u)
              _ => abort("knr: primitive")
            }
            let (rargs, a, nargs, stk) = get_native_args1(op, c, stk)
            KnI(pat_state, a, stk.prepend(Zprimitive(op, c, rargs, nargs)))
          } else {
            knr_ret(info, tab, pat_state, false, m, stk)
          }
        TSymbol(u, b, r) => match_symbol(info, tab, pat_state, fl, u, b, r, stk)
        TUndef => {
          m.set_ntrl()
          knr_ret(info, tab, pat_state, false, m, stk)
        }
      }
    FConstruct(c, u, args) => {
      let use_match = flags.set(fMATCH)
      let use_fix = flags.set(fFIX)
      match stk {
        More(Zshift(_) | Zupdate(_) | Zapp(_), tail=_) =>
          abort("knr: construct")
        More(ZcaseT(ci, _, pms, _, br, e), tail=s) if use_match => {
          let (br, e) = get_branch(info, ci, pms, c, u, args, br, e)
          KnIt(pat_state, e, br, s)
        }
        More(Zfix(fx, par), tail=s) if use_fix => {
          let stk2 = par.concat(append_stack([m], s))
          let (fxe, fxbd) = contract_fix_vect(fx.term)
          KnIt(pat_state, fxe, fxbd, stk2)
        }
        More(Zproj(p, _), tail=s) if use_match => {
          let rargs = drop_parameters(p.npars, args)
          KnI(pat_state, rargs[p.arg], s)
        }
        _ =>
          if is_irrelevant_constructor(info, c, u) {
            knr_ret(
              info,
              tab,
              pat_state,
              false,
              mk_irrelevant(),
              skip_irrelevant_stack(info, stk),
            )
          } else {
            knr_ret(info, tab, pat_state, false, m, stk)
          }
      }
    }
    FCoFix(cfx, e) =>
      if info.is_irrelevant(
          usubst_relevance(e, cfx.decl.names[cfx.index].relevance),
        ) {
        knr_ret(
          info,
          tab,
          pat_state,
          false,
          mk_irrelevant(),
          skip_irrelevant_stack(info, stk),
        )
      } else if flags.set(fCOFIX) {
        match strip_update_shift_app(m, stk) {
          (
            _,
            _,
            args,
            More(ZcaseT(_, _, _, _, _, _) | Zproj(_, _), tail=_) as stk2,
          ) => {
            let (fxe, fxbd) = contract_fix_vect(m.term)
            KnIt(pat_state, fxe, fxbd, args.concat(stk2))
          }
          (_, _, args, s) =>
            knr_ret(info, tab, pat_state, false, m, args.concat(s))
        }
      } else {
        knr_ret(info, tab, pat_state, false, m, stk)
      }
    FLetIn(_, v, _, bd, e) if flags.set(fZETA) =>
      KnIt(pat_state, usubs_cons(v, e), bd, stk)
    FInt(_) | FFloat(_) | FString(_) | FArray(_, _, _, _) =>
      match strip_update_shift_app(m, stk) {
        (_, m2, _, More(Zprimitive(op, c, rargs, nargs), tail=s)) => {
          let (rargs, nargs) = skip_native_args(rargs.prepend(m2), nargs)
          match nargs {
            Empty => {
              let args = rargs.rev().to_array()
              match fred_prim(info.env(), op, c.1, args) {
                Some(m) => KnI(pat_state, m, s)
                None => abort("knr: primitive reduction failed")
              }
            }
            More((kd, a), tail=nargs) => {
              guard! kd == Kwhnf
              KnI(pat_state, a, s.prepend(Zprimitive(op, c, rargs, nargs)))
            }
          }
        }
        (depth, _, _, stk) =>
          knr_ret(info, tab, pat_state, false, m, zshift(depth, stk))
      }
    FCaseInvert(ci, u, pms, p, iv, _, v, env) if flags.set(fMATCH) =>
      match case_inversion(info, tab, ci, u, pms, p, iv, v, env) {
        Some(c) => KnIt(pat_state, env, c, stk)
        None => knr_ret(info, tab, pat_state, false, m, stk)
      }
    FIrrelevant => {
      let stk = skip_irrelevant_stack(info, stk)
      knr_ret(info, tab, pat_state, false, m, stk)
    }
    FProd(_, _, _, _)
    | FAtom(_)
    | FInd(_, _)
    | FCaseInvert(_, _, _, _, _, _, _, _)
    | FProj(_, _, _)
    | FFix(_, _)
    | FEvar(_, _, _, _)
    | FLambda(_, _, _, _)
    | FFlex(_)
    | FRel(_)
    | FLetIn(_, _, _, _, _) => knr_ret(info, tab, pat_state, false, m, stk)
    FLOCKED
    | FCLOS(_, _)
    | FApp(_, _)
    | FCaseT(_, _, _, _, _, _, _)
    | FLIFT(_, _) => abort("knr: ruled out by knh")
  }
}

///|
fn knr_ret(
  info : ClosInfos,
  tab : ClosTab,
  pat_state : PatState,
  failed : Bool,
  m : FConstr,
  stk : Stack,
) -> Kn {
  match pat_state {
    PCons(patt, pat_state) => {
      let (m, stk) = strip_update_shift(m, stk)
      match_head(
        info,
        tab,
        pat_state,
        patt.next,
        patt.depth,
        patt.states,
        patt.patterns,
        m,
        stk,
      )
    }
    PNil(yes) => KnDone(if yes && failed { None } else { Some((m, stk)) })
  }
}

///|
/// One step of the reduction machine. Upstream's [knr], [knr_ret], [kni],
/// [knit] and the [RedPattern] matcher call one another in tail position,
/// which OCaml compiles into jumps, so a reduction of any length runs in
/// constant stack. MoonBit does not eliminate mutual tail calls; instead
/// the functions of that group return the tail call they would make as a
/// [Kn] value and [kn_run] performs it in a loop. Only the tail calls into
/// [kni]/[knit] (the unbounded ones: one per reduction step) and the
/// [knr_ret] calls of [try_unfoldfix] go through [Kn]; the matcher's
/// internal tail calls ([match_main] -> [match_elim] -> [match_main], ...)
/// stay direct, as their depth is bounded by the size of a rewrite rule's
/// pattern.
priv enum Kn {
  /// [kni info tab ~pat_state m stk]
  KnI(PatState, FConstr, Stack)
  /// [knit info tab ~pat_state e t stk]
  KnIt(PatState, USubs, Constr, Stack)
  /// [knr_ret info tab ~pat_state ~failed (m, stk)]
  KnRet(PatState, Bool, FConstr, Stack)
  /// The result of the whole reduction.
  KnDone((FConstr, Stack)?)
}

///|
/// Run the reduction machine from [k] until it returns.
fn kn_run(info : ClosInfos, tab : ClosTab, k : Kn) -> (FConstr, Stack)? raise {
  let mut k = k
  while true {
    @lib.Control::check_for_interrupt()
    match k {
      KnI(pat_state, m, stk) => {
        let (hm, s) = knh(info, m, stk)
        k = knr(info, tab, pat_state, hm, s)
      }
      KnIt(pat_state, e, t, stk) => {
        let (ht, s) = knht(info, e, t, stk)
        k = knr(info, tab, pat_state, ht, s)
      }
      KnRet(pat_state, failed, m, stk) =>
        k = knr_ret(info, tab, pat_state, failed, m, stk)
      KnDone(r) => return r
    }
  }
  panic()
}

///|
fn kni_p(
  info : ClosInfos,
  tab : ClosTab,
  pat_state : PatState,
  m : FConstr,
  stk : Stack,
) -> (FConstr, Stack)? raise {
  kn_run(info, tab, KnI(pat_state, m, stk))
}

///|
fn knit_p(
  info : ClosInfos,
  tab : ClosTab,
  pat_state : PatState,
  e : USubs,
  t : Constr,
  stk : Stack,
) -> (FConstr, Stack)? raise {
  kn_run(info, tab, KnIt(pat_state, e, t, stk))
}

///|
fn case_inversion(
  info : ClosInfos,
  tab : ClosTab,
  ci : CaseInfo,
  u : Instance,
  pms : Array[Constr],
  p : CaseReturn,
  indices : Array[FConstr],
  brs : Array[CaseBranch],
  env : USubs,
) -> Constr? raise {
  if brs.length() == 0 {
    return None
  }
  guard brs.length() == 1 && brs[0].names.length() == 0 else {
    abort("case_inversion")
  }
  let v = brs[0].body
  if indices.length() == 0 {
    return Some(v)
  }
  let u = usubst_instance(env, u)
  let pms = mk_clos_vect(env, pms)
  let mut psubst : Subs[SubsContent] = subs_id(0)
  for i in 0..<ci.npar {
    psubst = subs_cons(Regular(pms[i]), psubst)
  }
  let mib = info.env().lookup_mind(ci.ind.mind)
  let mip = mib.mind_packets[ci.ind.idx]
  let (_, indargs) = mip.mind_nf_lc[0]
  let (_, allargs) = decompose_app(indargs)
  let branch_indices = allargs[ci.npar:]
    .to_owned()
    .map(c => mk_clos({ subs: psubst, univs: u, }, c))
  let branch_subs = usubs_cons(
    mk_irrelevant(),
    usubs_consv(branch_indices, env),
  )
  let external_subs = usubs_cons(mk_irrelevant(), usubs_consv(indices, env))
  let branch_type = mk_clos(branch_subs, p.body)
  let external_type = mk_clos(external_subs, p.body)
  let tab = if info.i_cache.i_mode == Conversion { tab } else { create_tab() }
  let info = {
    ..info,
    i_cache: { ..info.i_cache, i_mode: Conversion, },
    i_flags: red_all,
  }
  if (conv_ref.val)(info, tab, branch_type, external_type) {
    Some(v)
  } else {
    None
  }
}

///|
/// CClosure.kni: weak head normal form of a closure on a stack.
pub fn kni(
  info : ClosInfos,
  tab : ClosTab,
  v : FConstr,
  stk : Stack,
) -> (FConstr, Stack) raise {
  kni_p(info, tab, PNil(false), v, stk).unwrap()
}

///|
pub fn knit(
  info : ClosInfos,
  tab : ClosTab,
  e : USubs,
  t : Constr,
  stk : Stack,
) -> (FConstr, Stack) raise {
  knit_p(info, tab, PNil(false), e, t, stk).unwrap()
}

///|
pub fn kh(
  info : ClosInfos,
  tab : ClosTab,
  v : FConstr,
  stk : Stack,
) -> FConstr raise {
  let (m, s) = kni(info, tab, v, stk)
  fapp_stack(m, s)
}

///|
/// Strong normalization: is [v] already a value?
fn is_val(v : FConstr) -> Bool {
  match v.term {
    FAtom(_) | FRel(_) | FInd(_, _) | FInt(_) | FFloat(_) | FString(_) => true
    FConstruct(_, _, args) => args.length() == 0
    FFlex(_) => v.mark == Ntrl
    FIrrelevant | FLOCKED => abort("is_val")
    _ => false
  }
}

///|
fn kl(info : ClosInfos, tab : ClosTab, m : FConstr) -> Constr raise {
  kl_loop(info, tab, KlS(m))
}

///|
fn klt(info : ClosInfos, tab : ClosTab, e : USubs, t : Constr) -> Constr raise {
  kl_loop(info, tab, KltS(e, t))
}

///|
/// A state of [kl_loop]: [kl info tab m], [klt info tab e t], or
/// [norm_head info tab m] after [kni].
priv enum KlState {
  KlS(FConstr)
  KltS(USubs, Constr)
  KlHead(FConstr)
}

///|
/// What remains to do with the result of a state of [kl_loop]: zip it with
/// a stack ([kl]); make it the last argument of a constructor whose other
/// arguments are read back ([norm_head]); make it the last argument of an
/// application with a stuck head ([klt]: the application, its head and
/// its other arguments read back).
priv enum KlFrame {
  KlZip(Stack)
  KlConstruct(FConstr, Array[Constr])
  KltApp(Constr, USubs, Array[Constr])
}

///|
/// [kl], [klt] and [norm_head]. Not as upstream, which are mutually
/// recursive: the last argument of a constructor or of an application with
/// a stuck head is read back by a loop, the rest of the work being kept in
/// [frames], so that deep terms ([S (S ...)], lists) do not exhaust a small
/// stack (a browser's). The steps are the same, in the same order.
fn kl_loop(info : ClosInfos, tab : ClosTab, st : KlState) -> Constr raise {
  let frames : Array[KlFrame] = []
  let leaf = for st = st {
    match st {
      KlS(m) => {
        if is_val(m) {
          break term_of_fconstr(m)
        }
        let (nm, s) = kni(info, tab, m, empty_stack)
        if info.i_cache.i_share {
          ignore(fapp_stack(nm, s))
        }
        frames.push(KlZip(s))
        continue KlHead(nm)
      }
      KlHead(m) => {
        if is_val(m) {
          break term_of_fconstr(m)
        }
        match m.term {
          FConstruct(_, _, args) if args.length() > 0 => {
            let n = args.length()
            let pre = Array::Array(capacity=n)
            for i in 0..<(n - 1) {
              pre.push(kl(info, tab, args[i]))
            }
            frames.push(KlConstruct(m, pre))
            continue KlS(args[n - 1])
          }
          _ => break norm_head(info, tab, m)
        }
      }
      KltS(e, t) =>
        match t {
          Rel(i) =>
            match expand_rel(i, e.subs) {
              Ok((n, Regular(mt))) => continue KlS(lift_fconstr(n, mt))
              Ok((n, HigherOrder(nargs, term))) => {
                guard! nargs == 0
                continue KlS(lift_fconstr(n, term))
              }
              Err((k, None)) => break if k == i { t } else { Rel(k) }
              Err((k, Some(p))) =>
                continue KlS(
                    lift_fconstr(k - p, { mark: Red, term: FFlex(RelKey(p)), }),
                  )
            }
          App(hd, args) => {
            let ts = info.i_flags.ts
            let is_stuck = match hd {
              Ind(_, _) | Construct(_, _) => true
              Const(cst, _) => !ts.is_transparent_constant(cst)
              Var(id) => !ts.is_transparent_variable(id)
              App(_, _) => abort("klt: nested App")
              _ => false
            }
            if is_stuck && args.length() > 0 {
              let n = args.length()
              let pre = Array::Array(capacity=n)
              for i in 0..<(n - 1) {
                pre.push(klt(info, tab, e, args[i]))
              }
              frames.push(KltApp(t, e, pre))
              continue KltS(e, args[n - 1])
            } else if is_stuck {
              break klt_node(info, tab, e, t)
            } else {
              // [klt_reduce]
              let (nm, s) = knit(info, tab, e, t, empty_stack)
              if info.i_cache.i_share {
                ignore(fapp_stack(nm, s))
              }
              frames.push(KlZip(s))
              continue KlHead(nm)
            }
          }
          _ => break klt_node(info, tab, e, t)
        }
    }
  }
  let mut r = leaf
  for i = frames.length() - 1; i >= 0; i = i - 1 {
    r = match frames[i] {
      KlZip(s) => zip_term(info, tab, r, s)
      KlConstruct(m, pre) => {
        guard m.term is FConstruct(c, u, _) else { abort("kl_loop") }
        pre.push(r)
        mk_app(Construct(c, u), pre)
      }
      KltApp(t, e, pre) => {
        guard t is App(hd, args) else { abort("kl_loop") }
        // (after the arguments, as in [klt])
        let hd2 = subst_instance_constr(e.univs, hd)
        let n = args.length()
        let mut same = physical_equal(hd2, hd) && physical_equal(args[n - 1], r)
        for j in 0..<(n - 1) {
          if !physical_equal(args[j], pre[j]) {
            same = false
            break
          }
        }
        if same {
          t
        } else {
          pre.push(r)
          App(hd2, pre)
        }
      }
    }
  }
  r
}

///|
/// The cases of [klt] other than variables and applications (see
/// [kl_loop]).
fn klt_node(
  info : ClosInfos,
  tab : ClosTab,
  e : USubs,
  t : Constr,
) -> Constr raise {
  match t {
    Rel(_) => abort("klt_node")
    App(hd, args) => {
      // a stuck head without arguments
      let args2 = smart_map_array(c => klt(info, tab, e, c), args)
      let hd2 = subst_instance_constr(e.univs, hd)
      if physical_equal(hd2, hd) && physical_equal(args2, args) {
        t
      } else {
        App(hd2, args2)
      }
    }
    Lambda(na, u, c) => {
      let na2 = usubst_binder(e, na)
      let u2 = klt(info, tab, e, u)
      let c2 = klt(info.push_relevance(na2), tab, usubs_lift(e), c)
      if physical_equal(na2, na) &&
        physical_equal(u2, u) &&
        physical_equal(c2, c) {
        t
      } else {
        Lambda(na2, u2, c2)
      }
    }
    Prod(na, u, v) => {
      let na2 = usubst_binder(e, na)
      let u2 = klt(info, tab, e, u)
      let v2 = klt(info.push_relevance(na2), tab, usubs_lift(e), v)
      if physical_equal(na2, na) &&
        physical_equal(u2, u) &&
        physical_equal(v2, v) {
        t
      } else {
        Prod(na2, u2, v2)
      }
    }
    Cast(t, _, _) => klt(info, tab, e, t)
    Var(_)
    | Const(_, _)
    | CoFix(_)
    | Fix(_)
    | Evar(_, _)
    | Case(_, _, _, _, _, _, _)
    | LetIn(_, _, _, _)
    | Proj(_, _, _)
    | Array(_, _, _, _) => klt_reduce(info, tab, e, t)
    Meta(_)
    | Sort(_)
    | Ind(_, _)
    | Construct(_, _)
    | Int(_)
    | Float(_)
    | String(_) => subst_instance_constr(e.univs, t)
  }
}

///|
fn klt_reduce(
  info : ClosInfos,
  tab : ClosTab,
  e : USubs,
  t : Constr,
) -> Constr raise {
  let (nm, s) = knit(info, tab, e, t, empty_stack)
  if info.i_cache.i_share {
    ignore(fapp_stack(nm, s))
  }
  zip_term(info, tab, norm_head(info, tab, nm), s)
}

///|
fn norm_recdecl(
  info : ClosInfos,
  tab : ClosTab,
  d : RecDecl,
  e : USubs,
) -> RecDecl raise {
  let na = d.names.map(x => usubst_binder(e, x))
  let infobd = info.push_relevances(na)
  let ftys = d.types.map(ty => klt(info, tab, e, ty))
  let fbds = d.bodies.map(bd => {
    klt(infobd, tab, usubs_liftn(na.length(), e), bd)
  })
  { names: na, types: ftys, bodies: fbds, }
}

///|
/// No redex: go up for atoms and already normalized terms, go down
/// otherwise.
fn norm_head(info : ClosInfos, tab : ClosTab, m : FConstr) -> Constr raise {
  if is_val(m) {
    return term_of_fconstr(m)
  }
  match m.term {
    FLambda(_, tys, f, e) => {
      let mut e = e
      let mut info = info
      let mut rvtys = @list.List([])
      for p in tys {
        let na = usubst_binder(e, p.0)
        let ty = klt(info, tab, e, p.1)
        info = info.push_relevance(na)
        e = usubs_lift(e)
        rvtys = rvtys.prepend((na, ty))
      }
      let bd = klt(info, tab, e, f)
      compose_lam(rvtys, bd)
    }
    FLetIn(na, a, b, f, e) => {
      let na = usubst_binder(e, na)
      let c = klt(info.push_relevance(na), tab, usubs_lift(e), f)
      LetIn(na, kl(info, tab, a), kl(info, tab, b), c)
    }
    FProd(na, dom, rng, e) => {
      let na = usubst_binder(e, na)
      let rng = klt(info.push_relevance(na), tab, usubs_lift(e), rng)
      Prod(na, kl(info, tab, dom), rng)
    }
    FCoFix(cfx, e) =>
      CoFix({ ..cfx, decl: norm_recdecl(info, tab, cfx.decl, e), })
    FFix(fx, e) => Fix({ ..fx, decl: norm_recdecl(info, tab, fx.decl, e), })
    FEvar(ev, args, env, repack) =>
      repack(ev, args.map(a => klt(info, tab, env, a)))
    FProj(p, r, c) => Proj(p, r, kl(info, tab, c))
    FArray(u, a, ty, lft) => {
      let def = kl(info, tab, lift_fconstr(lft, a.default()))
      let elems = a.to_array().0.map(x => kl(info, tab, lift_fconstr(lft, x)))
      let ty = kl(info, tab, lift_fconstr(lft, ty))
      Array(u, elems, def, ty)
    }
    FConstruct(c, u, args) =>
      mk_app(Construct(c, u), args.map(a => kl(info, tab, a)))
    FLOCKED
    | FRel(_)
    | FAtom(_)
    | FFlex(_)
    | FInd(_, _)
    | FApp(_, _)
    | FCaseT(_, _, _, _, _, _, _)
    | FCaseInvert(_, _, _, _, _, _, _, _)
    | FLIFT(_, _)
    | FCLOS(_, _)
    | FInt(_)
    | FFloat(_)
    | FString(_) => term_of_fconstr(m)
    FIrrelevant => abort("norm_head: irrelevant")
  }
}

///|
fn zip_term(
  info : ClosInfos,
  tab : ClosTab,
  m : Constr,
  stk : Stack,
) -> Constr raise {
  match stk {
    Empty => m
    More(Zapp(args), tail=s) =>
      zip_term(info, tab, mk_app(m, args.map(a => kl(info, tab, a))), s)
    More(ZcaseT(ci, u, pms, p, br, e), tail=s) => {
      let r = usubst_relevance(e, p.relevance)
      let u = usubst_instance(e, u)
      let pnas = p.names.map(x => usubst_binder(e, x))
      let pbody = klt(info, tab, usubs_liftn(pnas.length(), e), p.body)
      let brs = br.map(b => {
        let nas = b.names.map(x => usubst_binder(e, x))
        {
          names: nas,
          body: klt(info, tab, usubs_liftn(nas.length(), e), b.body),
        }
      })
      let t = Case(
        ci,
        u,
        pms.map(c => klt(info, tab, e, c)),
        { names: pnas, body: pbody, relevance: r, },
        NoInvert,
        m,
        brs,
      )
      zip_term(info, tab, t, s)
    }
    More(Zproj(p, r), tail=s) =>
      zip_term(info, tab, Proj({ repr: p, unfolded: true, }, r, m), s)
    More(Zfix(fx, par), tail=s) => {
      let h = mk_app(zip_term(info, tab, kl(info, tab, fx), par), [m])
      zip_term(info, tab, h, s)
    }
    More(Zshift(n), tail=s) => zip_term(info, tab, lift(n, m), s)
    More(Zupdate(_), tail=s) => zip_term(info, tab, m, s)
    More(Zprimitive(_, c, rargs, kargs), tail=s) => {
      let mut args = kargs.map(p => kl(info, tab, p.1)).prepend(m)
      for a in rargs {
        args = args.prepend(kl(info, tab, a))
      }
      let h = mk_app(Const(c.0, c.1), args.to_array())
      zip_term(info, tab, h, s)
    }
  }
}

///|
/// Weak reduction.
pub fn whd_val(info : ClosInfos, tab : ClosTab, v : FConstr) -> Constr raise {
  term_of_fconstr(kh(info, tab, v, empty_stack))
}

///|
/// Strong reduction.
pub fn norm_val(info : ClosInfos, tab : ClosTab, v : FConstr) -> Constr raise {
  kl(info, tab, v)
}

///|
pub fn norm_term(
  info : ClosInfos,
  tab : ClosTab,
  e : USubs,
  t : Constr,
) -> Constr raise {
  klt(info, tab, e, t)
}

///|
pub fn whd_stack(
  infos : ClosInfos,
  tab : ClosTab,
  m : FConstr,
  stk : Stack,
) -> (FConstr, Stack) raise {
  match m.mark {
    Ntrl => knh(infos, m, stk)
    Red | Cstr => {
      let k = kni(infos, tab, m, stk)
      if infos.i_cache.i_share {
        let (m2, stk2) = k
        if !(physical_equal(m, m2) && physical_equal(stk, stk2)) {
          ignore(zip(m2, stk2))
        }
      }
      k
    }
  }
}

///|
pub fn create_infos(
  i_mode : ReductionMode,
  univs? : UGraph,
  evars? : EvarHandler,
  i_flags : Reds,
  i_env : Env,
) -> ClosInfos {
  let i_sigma = match evars {
    Some(e) => e
    None => default_evar_handler(i_env)
  }
  let i_univs = match univs {
    Some(u) => u
    None => i_env.universes()
  }
  let i_share = i_env.typing_flags().share_reduction
  {
    i_flags,
    i_relevances: @list.List([]),
    i_cache: { i_env, i_sigma, i_share, i_univs, i_mode, },
  }
}

///|
pub fn create_conv_infos(
  univs? : UGraph,
  evars? : EvarHandler,
  flags : Reds,
  env : Env,
) -> ClosInfos {
  create_infos(Conversion, univs?, evars?, flags, env)
}

///|
pub fn create_clos_infos(
  univs? : UGraph,
  evars? : EvarHandler,
  flags : Reds,
  env : Env,
) -> ClosInfos {
  create_infos(Reduction, univs?, evars?, flags, env)
}

///|
pub fn ClosInfos::oracle(self : ClosInfos) -> Oracle {
  self.i_cache.i_env.oracle()
}

///|
pub fn ClosInfos::with_reds(self : ClosInfos, reds : Reds) -> ClosInfos {
  { ..self, i_flags: reds, }
}

///|
/// CClosure.unfold_ref_with_args
pub fn unfold_ref_with_args(
  infos : ClosInfos,
  tab : ClosTab,
  fl : TableKey,
  v : Stack,
) -> (FConstr, Stack)? raise {
  match tab.lookup(infos, fl) {
    TDef(def, _) => Some((def, v))
    TPrimitive(op) if check_native_args(op, v) => {
      let c = match fl {
        ConstKey(c, u) => (c, u)
        _ => abort("unfold_ref_with_args")
      }
      let (rargs, a, nargs, v) = get_native_args1(op, c, v)
      Some((a, v.prepend(Zprimitive(op, c, rargs, nargs)).prepend(Zupdate(a))))
    }
    TSymbol(u, b, r) => {
      let infos = infos.with_reds(red_all)
      kn_run(infos, tab, match_symbol(infos, tab, PNil(true), fl, u, b, r, v))
    }
    TUndef | TPrimitive(_) => None
  }
}

///|
pub fn get_ref_mask(
  info : ClosInfos,
  tab : ClosTab,
  fl : TableKey,
) -> Array[Bool] {
  match tab.lookup(info, fl) {
    TDef(_, mask) => mask
    _ => []
  }
}
