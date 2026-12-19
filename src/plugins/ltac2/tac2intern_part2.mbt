// Port of plugins/ltac2/tac2intern.ml (part 2): pattern analysis for
// non-exhaustiveness and useless patterns, pattern-matching compilation.
// See tac2intern.mbt for the deviations.

// List helpers (CList) ------------------------------------------------------

///|
/// [List.hd]
fn[A] t2intern_hd(l : @list.List[A]) -> A {
  match l {
    More(x, ..) => x
    Empty => abort("Tac2intern: List.hd")
  }
}

///|
/// [List.tl]
fn[A] t2intern_tl(l : @list.List[A]) -> @list.List[A] {
  match l {
    More(_, tail~) => tail
    Empty => abort("Tac2intern: List.tl")
  }
}

///|
/// [List.nth]
fn[A] t2intern_nth(l : @list.List[A], n : Int32) -> A {
  match l.nth(n) {
    Some(x) => x
    None => abort("Tac2intern: List.nth")
  }
}

///|
/// [List.map2] (lengths are equal by construction)
fn[A, B, C] t2intern_map2(
  f : (A, B) -> C raise?,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[C] raise? {
  let a1 = l1.to_array()
  let a2 = l2.to_array()
  guard a1.length() == a2.length() else { abort("Tac2intern: List.map2") }
  let res = []
  for i in 0..<a1.length() {
    res.push(f(a1[i], a2[i]))
  }
  @list.List(res)
}

///|
/// [List.filteri (fun j' _ -> not (Int.equal j j'))]
fn[A] t2intern_remove_nth(l : @list.List[A], j : Int32) -> @list.List[A] {
  let res = []
  for i, x in l {
    if i != j {
      res.push(x)
    }
  }
  @list.List(res)
}

///|
/// [List.map_append]
fn[A, B] t2intern_map_append(
  f : (A) -> @list.List[B] raise?,
  l : @list.List[A],
) -> @list.List[B] raise? {
  l.map(f).flatten()
}

// Pattern analysis ----------------------------------------------------------
//
// Pattern analysis for non-exhaustiveness and (TODO) useless patterns based
// on "Warnings for pattern matching", Luc Maranget, Journal of Functional
// Programming, 17(3), 2007

///|
type T2internWipPat = @lib.CAst[T2internWipPatR]

///|
/// [default_row]
fn t2intern_default_row(
  row : @list.List[T2internWipPat],
) -> @list.List[@list.List[T2internWipPat]] {
  match row {
    Empty => abort("Tac2intern.default_matrix: assertion failed")
    More(p, tail=rest) =>
      match p.v {
        WPatRef(_) | WPatAtm(_) => @list.List([])
        WPatVar(_) => @list.List::singleton(rest)
        WPatOr(pats) =>
          t2intern_map_append(
            t2intern_default_row,
            pats.map(x => @list.List::cons(x, rest)),
          )
        WPatAs(p, _) => t2intern_default_row(@list.List::cons(p, rest))
      }
  }
}

///|
/// [default_matrix]
fn t2intern_default_matrix(
  pats : @list.List[@list.List[T2internWipPat]],
) -> @list.List[@list.List[T2internWipPat]] {
  t2intern_map_append(t2intern_default_row, pats)
}

///|
/// [generalized_ctor]
priv enum T2internGeneralizedCtor {
  AtomCtor(Atom)
  OtherCtor(CtorDataForPatterns)
}

///|
/// [root_ctors]
fn t2intern_root_ctors(
  p : T2internWipPat,
) -> @list.List[T2internGeneralizedCtor] {
  match p.v {
    WPatVar(_) => @list.List([])
    WPatRef(ctor, _) => @list.List::singleton(OtherCtor(ctor))
    WPatAtm(a) => @list.List::singleton(AtomCtor(a))
    WPatOr(pats) => t2intern_map_append(t2intern_root_ctors, pats)
    WPatAs(p, _) => t2intern_root_ctors(p)
  }
}

///|
/// [missing_ctors]
priv enum T2internMissingCtors {
  MUnknown
  MExtension(example~ : Atom?)
  MKnown(@list.List[CtorDataForPatterns])
}

///|
/// [maybe_missing_ctors]
priv enum T2internMaybeMissingCtors {
  Missing(T2internMissingCtors)
  NoMissing(@list.List[CtorDataForPatterns])
}

///|
/// [make_ctor ctyp tdata is_const n]
fn t2intern_make_ctor(
  ctyp : @kernel.KerName?,
  tdata : GlbAlgType,
  is_const : Bool,
  n : Int32,
) -> CtorDataForPatterns {
  let cnargs = if is_const {
    0
  } else {
    fn find(
      n : Int32,
      l : @list.List[(@lib.UserWarn?, String, @list.List[GlbTypexpr[Int32]])],
    ) -> Int32 {
      match l {
        Empty => abort("Tac2intern.make_ctor: assertion failed")
        More((_, _, Empty), tail=rem) => find(n, rem)
        More((_, _, argtys), tail=rem) =>
          if n == 0 {
            argtys.length()
          } else {
            find(n - 1, rem)
          }
      }
    }

    find(n, tdata.galg_constructors)
  }
  { ctyp, cindx: Closed(n), cnargs, }
}

///|
/// [make_int_example ints]
fn t2intern_make_int_example(ints : @sorted_set.SortedSet[Int32]) -> Int32 {
  let mut i = 0
  while ints.contains(i) {
    i += 1
  }
  i
}

///|
/// [make_string_example strings]
fn t2intern_make_string_example(
  strings : @sorted_set.SortedSet[String],
) -> String {
  let mut s = ""
  while strings.contains(s) {
    s = s + "*"
  }
  s
}

///|
/// [make_atom_example]
fn t2intern_make_atom_example(l : @list.List[T2internGeneralizedCtor]) -> Atom {
  match l {
    More(AtomCtor(AtmInt(i)), tail=rest) => {
      let ints = rest.fold(init=@sorted_set.SortedSet::singleton(i), (ints, c) => {
        match c {
          AtomCtor(AtmInt(i)) => ints.insert(i)
          _ => abort("Tac2intern.make_atom_example: assertion failed")
        }
      })
      AtmInt(t2intern_make_int_example(ints))
    }
    More(AtomCtor(AtmStr(s)), tail=rest) => {
      let strings = rest.fold(init=@sorted_set.SortedSet::singleton(s), (
        strings,
        c,
      ) => {
        match c {
          AtomCtor(AtmStr(s)) => strings.insert(s)
          _ => abort("Tac2intern.make_atom_example: assertion failed")
        }
      })
      AtmStr(t2intern_make_string_example(strings))
    }
    More(OtherCtor(_), ..) | Empty =>
      abort("Tac2intern.make_atom_example: assertion failed")
  }
}

///|
/// [missing_ctors_from env t ctors]: we assume all the constructors in the
/// list are from the same type t.
fn t2intern_missing_ctors_from(
  env : TypingEnv,
  t : GlbTypexpr[Int32],
  ctors : @list.List[T2internGeneralizedCtor],
) -> T2internMaybeMissingCtors raise {
  match ctors {
    Empty =>
      // patterns are all wildcards
      // TODO handle match on deep empty eg (empty,empty)
      if t2intern_is_empty_type(env, t) {
        NoMissing(@list.List([]))
      } else {
        Missing(MUnknown)
      }
    More(AtomCtor(_), ..) as l =>
      Missing(MExtension(example=Some(t2intern_make_atom_example(l))))
    More(OtherCtor({ ctyp: None, cnargs, .. }), ..) =>
      // tuple has 1 constructor
      NoMissing(@list.List::singleton(t2intern_ctor_data_of_tuple(cnargs)))
    More(OtherCtor({ cindx: Open(_), .. }), ..) =>
      Missing(MExtension(example=None))
    More(OtherCtor({ ctyp: Some(ctyp), .. } as data), ..) as ctors => {
      let (_, tdata) = interp_type(ctyp)
      match tdata {
        GTydOpn | GTydDef(_) =>
          abort("Tac2intern.missing_ctors_from: assertion failed")
        GTydRec(_) => NoMissing(@list.List::singleton(data))
        GTydAlg(tdata) => {
          let const_ = Array::make(tdata.galg_nconst, false)
          let nonconst = Array::make(tdata.galg_nnonconst, false)
          for c in ctors {
            match c {
              OtherCtor({ cindx: Closed(i), cnargs, .. }) => {
                let which = if cnargs == 0 { const_ } else { nonconst }
                which[i] = true
              }
              AtomCtor(_) | OtherCtor({ cindx: Open(_), .. }) =>
                abort("Tac2intern.missing_ctors_from: assertion failed")
            }
          }
          let fold = (
            is_const : Bool,
            i : Int32,
            acc : (
              @list.List[CtorDataForPatterns],
              @list.List[CtorDataForPatterns],
            ),
            ispresent : Bool,
          ) => {
            let (missing, present) = acc
            let ctor = t2intern_make_ctor(data.ctyp, tdata, is_const, i)
            if ispresent {
              (missing, @list.List::cons(ctor, present))
            } else {
              (@list.List::cons(ctor, missing), present)
            }
          }
          let mut acc = (@list.List([]), @list.List([]))
          for i, b in nonconst {
            acc = fold(false, i, acc, b)
          }
          for i, b in const_ {
            acc = fold(true, i, acc, b)
          }
          let (missing, present) = acc
          if missing.is_empty() {
            NoMissing(present)
          } else {
            Missing(MKnown(missing))
          }
        }
      }
    }
  }
}

///|
/// [specialized_types env ts ctor]
fn t2intern_specialized_types(
  env : TypingEnv,
  ts : @list.List[GlbTypexpr[Int32]],
  ctor : T2internGeneralizedCtor,
) -> @list.List[GlbTypexpr[Int32]] raise {
  match ts {
    Empty => abort("Tac2intern.specialized_types: assertion failed")
    More(t, tail=rest) => {
      let argts = match ctor {
        AtomCtor(_) => @list.List([])
        OtherCtor({ ctyp: None, cnargs: n, .. }) => {
          let argts = @list.List(Array::makei(n, _ => GTypVar(fresh_id(env))))
          typing_env_unify(env, t, GTypRef(Tuple(n), argts))
          argts
        }
        OtherCtor({ cindx: Open(kn), .. }) => {
          let data = interp_constructor(kn)
          let subst = Array::makei(data.cdata_prms, _ => fresh_id(env))
          let substf = (i : Int32) => GTypVar(subst[i])
          let types = data.cdata_args.map(t => typing_env_subst_type(substf, t))
          let targs = @list.List(Array::makei(data.cdata_prms, substf))
          let ans = GTypRef(Other(data.cdata_type), targs)
          typing_env_unify(env, t, ans)
          types
        }
        OtherCtor({ ctyp: Some(ctyp), cnargs, cindx: Closed(i), }) => {
          let (ntargs, tdata) = interp_type(ctyp)
          match tdata {
            GTydOpn | GTydDef(_) =>
              abort("Tac2intern.specialized_types: assertion failed")
            GTydRec(tdata) => {
              let subst = Array::makei(ntargs, _ => fresh_id(env))
              let substf = (i : Int32) => GTypVar(subst[i])
              let types = tdata.map(f => typing_env_subst_type(substf, f.2))
              let targs = @list.List(Array::makei(ntargs, substf))
              let ans = GTypRef(Other(ctyp), targs)
              typing_env_unify(env, t, ans)
              types
            }
            GTydAlg(tdata) => {
              let ctors = tdata.galg_constructors.filter(c => {
                let (_, _, argts) = c
                if cnargs == 0 {
                  argts.is_empty()
                } else {
                  !argts.is_empty()
                }
              })
              let (_, _, argts) = t2intern_nth(ctors, i)
              let subst = Array::makei(ntargs, _ => fresh_id(env))
              let substf = (i : Int32) => GTypVar(subst[i])
              let types = argts.map(t => typing_env_subst_type(substf, t))
              let targs = @list.List(Array::makei(ntargs, substf))
              let ans = GTypRef(Other(ctyp), targs)
              typing_env_unify(env, t, ans)
              types
            }
          }
        }
      }
      argts.concat(rest)
    }
  }
}

///|
/// [specialized_multi_matrix (patsP, patsQ, patsR) ctor]
fn[Q, R] t2intern_specialized_multi_matrix(
  pats : (@list.List[@list.List[T2internWipPat]], @list.List[Q], @list.List[R]),
  ctor : T2internGeneralizedCtor,
) -> (@list.List[@list.List[T2internWipPat]], @list.List[Q], @list.List[R]) {
  let (patsP, patsQ, patsR) = pats
  let same_atom = (atm : Atom, atm_ : Atom) => {
    match (atm, atm_) {
      (AtmInt(i), AtmInt(j)) => i == j
      (AtmStr(i), AtmStr(j)) => i == j
      (AtmInt(_), AtmStr(_)) | (AtmStr(_), AtmInt(_)) =>
        // by typing
        abort("Tac2intern.specialized_multi_matrix: assertion failed")
    }
  }
  let same_ctor_indx = (i : CtorIndx, j : CtorIndx) => {
    match (i, j) {
      (Closed(i), Closed(j)) => i == j
      (Open(kn), Open(kn_)) => kn == kn_
      (Closed(_), Open(_)) | (Open(_), Closed(_)) => false
    }
  }
  let same_ctor = (
    ctor : T2internGeneralizedCtor,
    ctor_ : T2internGeneralizedCtor,
  ) => {
    match (ctor, ctor_) {
      (AtomCtor(atm), AtomCtor(atm_)) => same_atom(atm, atm_)
      (OtherCtor(ctor), OtherCtor(ctor_)) =>
        ctor.cnargs == ctor_.cnargs && same_ctor_indx(ctor.cindx, ctor_.cindx)
      (AtomCtor(_), OtherCtor(_)) | (OtherCtor(_), AtomCtor(_)) =>
        // by typing
        abort("Tac2intern.specialized_multi_matrix: assertion failed")
    }
  }
  fn special_row(
    rowP : @list.List[T2internWipPat],
    rowQ : Q,
    rowR : R,
  ) -> @list.List[(@list.List[T2internWipPat], Q, R)] {
    match rowP {
      Empty => abort("Tac2intern.specialized_multi_matrix: assertion failed")
      More(p, tail=rest) =>
        match p.v {
          WPatRef(ctor_, args) =>
            if same_ctor(ctor, OtherCtor(ctor_)) {
              @list.List::singleton((args.concat(rest), rowQ, rowR))
            } else {
              @list.List([])
            }
          WPatAtm(atm) =>
            if same_ctor(ctor, AtomCtor(atm)) {
              @list.List::singleton((rest, rowQ, rowR))
            } else {
              @list.List([])
            }
          WPatVar(_) =>
            match ctor {
              OtherCtor(ctor) =>
                @list.List::singleton(
                  (
                    @list.List::repeat(ctor.cnargs, t2intern_catchall()).concat(
                      rest,
                    ),
                    rowQ,
                    rowR,
                  ),
                )
              AtomCtor(_) => @list.List::singleton((rest, rowQ, rowR))
            }
          WPatOr(pats) =>
            t2intern_map_append(
              x => special_row(@list.List::cons(x, rest), rowQ, rowR),
              pats,
            )
          WPatAs(p, _) => special_row(@list.List::cons(p, rest), rowQ, rowR)
        }
    }
  }

  let a1 = patsP.to_array()
  let a2 = patsQ.to_array()
  let a3 = patsR.to_array()
  guard a1.length() == a2.length() && a1.length() == a3.length() else {
    abort("Tac2intern: List.map3")
  }
  let rows = []
  for i in 0..<a1.length() {
    rows.push(special_row(a1[i], a2[i], a3[i]))
  }
  let res = @list.List(rows).flatten()
  // [List.split3]
  (res.map(x => x.0), res.map(x => x.1), res.map(x => x.2))
}

///|
/// [specialized_matrix pats ctor]
fn t2intern_specialized_matrix(
  pats : @list.List[@list.List[T2internWipPat]],
  ctor : T2internGeneralizedCtor,
) -> @list.List[@list.List[T2internWipPat]] {
  // because the dummy lists are [unit list] we are guaranteed that they
  // don't get mixed with [pats], they just get some elements dropped or
  // copied
  let dummy = @list.List::repeat(pats.length(), ())
  let (pats, _, _) = t2intern_specialized_multi_matrix(
    (pats, dummy, dummy),
    ctor,
  )
  pats
}

///|
/// [lift_interned_pat pat]
fn t2intern_lift_interned_pat(pat : T2internWipPat) -> PartialPat {
  pat.map(t2intern_lift_interned_pat_r)
}

///|
/// [lift_interned_pat_r]
fn t2intern_lift_interned_pat_r(p : T2internWipPatR) -> PartialPatR {
  match p {
    WPatVar(x) => PPVar(x)
    WPatAtm(a) => PPAtom(a)
    WPatRef(ctor, pats) => PPRef(ctor, pats.map(t2intern_lift_interned_pat))
    WPatOr(pats) => PPOr(pats.map(t2intern_lift_interned_pat))
    WPatAs(p, x) => PPAs(t2intern_lift_interned_pat(p), x.v)
  }
}

///|
/// [missing_matches env ts pats n]
/// invariant: ts is n types, pats is a matrix with n columns ([nth pats i]
/// is row i)
fn t2intern_missing_matches(
  env : TypingEnv,
  ts : @list.List[GlbTypexpr[Int32]],
  pats : @list.List[@list.List[T2internWipPat]],
  n : Int32,
) -> @list.List[PartialPat]? raise {
  match n {
    0 =>
      match pats {
        Empty => Some(@list.List([]))
        More(_) => None
      }
    _ => {
      let root_ctors = t2intern_map_append(
        t2intern_root_ctors,
        pats.map(t2intern_hd),
      )
      match t2intern_missing_ctors_from(env, t2intern_hd(ts), root_ctors) {
        NoMissing(ctors) =>
          t2intern_specialized_missing_matches(env, ts, pats, n, ctors)
        Missing(missing_ctors) =>
          match
            t2intern_missing_matches(
              env,
              t2intern_tl(ts),
              t2intern_default_matrix(pats),
              n - 1,
            ) {
            None => None
            Some(missing) =>
              match missing_ctors {
                MUnknown =>
                  Some(
                    @list.List::cons(
                      t2intern_lift_interned_pat(t2intern_catchall()),
                      missing,
                    ),
                  )
                MExtension(example~) =>
                  Some(
                    @list.List::cons(
                      @lib.CAst::make(PPExtension(example~)),
                      missing,
                    ),
                  )
                MKnown(missing_ctors) => {
                  let misspats = missing_ctors.map(ctor => {
                    @lib.CAst::make(
                      WPatRef(
                        ctor,
                        @list.List::repeat(ctor.cnargs, t2intern_catchall()),
                      ),
                    )
                  })
                  Some(
                    @list.List::cons(
                      t2intern_lift_interned_pat(t2intern_pat_or(misspats)),
                      missing,
                    ),
                  )
                }
              }
          }
      }
    }
  }
}

///|
/// [specialized_missing_matches env ts pats n ctors]
fn t2intern_specialized_missing_matches(
  env : TypingEnv,
  ts : @list.List[GlbTypexpr[Int32]],
  pats : @list.List[@list.List[T2internWipPat]],
  n : Int32,
  ctors : @list.List[CtorDataForPatterns],
) -> @list.List[PartialPat]? raise {
  match ctors {
    Empty => None
    More(ctor, tail=rest) =>
      match
        t2intern_missing_matches(
          env,
          t2intern_specialized_types(env, ts, OtherCtor(ctor)),
          t2intern_specialized_matrix(pats, OtherCtor(ctor)),
          ctor.cnargs + n - 1,
        ) {
        None => t2intern_specialized_missing_matches(env, ts, pats, n, rest)
        Some(missing) => {
          // [List.chop]
          guard missing.length() >= ctor.cnargs else {
            raise Failure("List.chop")
          }
          let args = missing.take(ctor.cnargs)
          let missing = missing.drop(ctor.cnargs)
          // TODO continue recursing for more exhaustive output?
          Some(@list.List::cons(@lib.CAst::make(PPRef(ctor, args)), missing))
        }
      }
  }
}

///|
/// [check_no_missing_pattern env t pats]
fn t2intern_check_no_missing_pattern(
  env : TypingEnv,
  t : GlbTypexpr[Int32],
  pats : @list.List[T2internWipPat],
) -> Unit raise {
  match
    t2intern_missing_matches(
      env,
      @list.List::singleton(t),
      pats.map(x => @list.List::singleton(x)),
      1,
    ) {
    None => ()
    Some(missing) => {
      let missing = match missing {
        More(x, tail=Empty) => x
        _ => abort("Tac2intern.check_no_missing_pattern: assertion failed")
      }
      @lib.user_err(
        @lib.str(
          "Non exhaustive match. Values in this pattern are not matched:",
        ) +
        @lib.fnl() +
        pr_partial_pat(missing),
      )
    }
  }
}

///|
/// [utility]
priv enum T2internUtility {
  Useless
  PartiallyUseless(@list.List[@lib.Loc?])
}

///|
/// [combine_utilities us]
fn t2intern_combine_utilities(
  us : @list.List[(@lib.Loc?, T2internUtility?)],
) -> T2internUtility? {
  let fold = (
    acc : (Bool, @list.List[@list.List[@lib.Loc?]]),
    u : (@lib.Loc?, T2internUtility?),
  ) => {
    let (all_useless, useless_locs) = acc
    match u {
      (_, None) => (false, useless_locs)
      (loc, Some(Useless)) =>
        (
          all_useless,
          @list.List::cons(@list.List::singleton(loc), useless_locs),
        )
      (_, Some(PartiallyUseless(locs))) =>
        (false, @list.List::cons(locs, useless_locs))
    }
  }
  let (all_useless, useless_locs) = us.fold(init=(true, @list.List([])), fold)
  if useless_locs.is_empty() {
    None
  } else if all_useless {
    Some(Useless)
  } else {
    Some(PartiallyUseless(useless_locs.rev().flatten()))
  }
}

///|
/// [simple_utility env ts pats q]
fn t2intern_simple_utility(
  env : TypingEnv,
  ts : @list.List[GlbTypexpr[Int32]],
  pats : @list.List[@list.List[T2internWipPat]],
  q : @list.List[T2internWipPat],
) -> Bool raise {
  match q {
    Empty =>
      match pats {
        Empty => true
        More(_) => false
      }
    More(pat, tail=q) =>
      match pat.v {
        WPatAs(p, _) =>
          t2intern_simple_utility(env, ts, pats, @list.List::cons(p, q))
        WPatRef(ctor, args) => {
          let ctor = OtherCtor(ctor)
          t2intern_simple_utility(
            env,
            t2intern_specialized_types(env, ts, ctor),
            t2intern_specialized_matrix(pats, ctor),
            args.concat(q),
          )
        }
        WPatAtm(atm) => {
          let ctor = AtomCtor(atm)
          t2intern_simple_utility(
            env,
            t2intern_specialized_types(env, ts, ctor),
            t2intern_specialized_matrix(pats, ctor),
            q,
          )
        }
        WPatOr(ps) =>
          ps.any(p => {
            t2intern_simple_utility(env, ts, pats, @list.List::cons(p, q))
          })
        WPatVar(_) => {
          let root_ctors = t2intern_map_append(
            t2intern_root_ctors,
            pats.map(t2intern_hd),
          )
          match t2intern_missing_ctors_from(env, t2intern_hd(ts), root_ctors) {
            NoMissing(ctors) =>
              ctors.any(ctor => {
                let gctor = OtherCtor(ctor)
                t2intern_simple_utility(
                  env,
                  t2intern_specialized_types(env, ts, gctor),
                  t2intern_specialized_matrix(pats, gctor),
                  @list.List::repeat(ctor.cnargs, t2intern_catchall()).concat(q),
                )
              })
            Missing(_) =>
              t2intern_simple_utility(
                env,
                t2intern_tl(ts),
                t2intern_default_matrix(pats),
                q,
              )
          }
        }
      }
  }
}

///|
type T2internMatrix = @list.List[@list.List[T2internWipPat]]

///|
/// [utility env (tP, tQ, tR) (preP, preQ, preR) (p, q, r)]
/// each component of a tuple has as many cols as the corresponding component
/// of the other tuples each component of [prefix] has as many rows as the
/// other components of [prefix]
fn t2intern_utility(
  env : TypingEnv,
  t : (
    @list.List[GlbTypexpr[Int32]],
    @list.List[GlbTypexpr[Int32]],
    @list.List[GlbTypexpr[Int32]],
  ),
  prefix : (T2internMatrix, T2internMatrix, T2internMatrix),
  pqr : (
    @list.List[T2internWipPat],
    @list.List[T2internWipPat],
    @list.List[T2internWipPat],
  ),
) -> T2internUtility? raise {
  let (tP, tQ, tR) = t
  let (preP, preQ, preR) = prefix
  let (p, q, r) = pqr
  match p {
    More(p1, tail=p) =>
      match p1.v {
        WPatAs(p1, _) =>
          t2intern_utility(env, t, prefix, (@list.List::cons(p1, p), q, r))
        WPatRef(ctor, pats) => {
          let ctor = OtherCtor(ctor)
          let t = (t2intern_specialized_types(env, tP, ctor), tQ, tR)
          let prefix = t2intern_specialized_multi_matrix(prefix, ctor)
          t2intern_utility(env, t, prefix, (pats.concat(p), q, r))
        }
        WPatAtm(atm) => {
          let ctor = AtomCtor(atm)
          let t = (t2intern_specialized_types(env, tP, ctor), tQ, tR)
          let prefix = t2intern_specialized_multi_matrix(prefix, ctor)
          t2intern_utility(env, t, prefix, (p, q, r))
        }
        WPatVar(_) => {
          let t = (t2intern_tl(tP), @list.List::cons(t2intern_hd(tP), tQ), tR)
          let prefix = (
            preP.map(t2intern_tl),
            t2intern_map2(
              (preP, preQ) => @list.List::cons(t2intern_hd(preP), preQ),
              preP,
              preQ,
            ),
            preR,
          )
          t2intern_utility(env, t, prefix, (p, @list.List::cons(p1, q), r))
        }
        WPatOr(_) => {
          let t = (t2intern_tl(tP), tQ, @list.List::cons(t2intern_hd(tP), tR))
          let prefix = (
            preP.map(t2intern_tl),
            preQ,
            t2intern_map2(
              (preP, preR) => @list.List::cons(t2intern_hd(preP), preR),
              preP,
              preR,
            ),
          )
          t2intern_utility(env, t, prefix, (p, q, @list.List::cons(p1, r)))
        }
      }
    Empty =>
      match r {
        Empty =>
          if t2intern_simple_utility(env, tQ, preQ, q) {
            None
          } else {
            Some(Useless)
          }
        More(_) => {
          let utilities = r.mapi((j, rj) => {
            let t = (
              @list.List::singleton(t2intern_nth(tR, j)),
              t2intern_remove_nth(tR, j).concat(tQ),
              @list.List([]),
            )
            let r_no_j = t2intern_remove_nth(r, j)
            let preRj = preR.map(x => @list.List::singleton(t2intern_nth(x, j)))
            let preR_no_j = preR.map(x => t2intern_remove_nth(x, j))
            let r_no_j_plus_q = r_no_j.concat(q)
            let pats = match rj.v {
              WPatOr(pats) => pats
              _ => abort("Tac2intern.utility: assertion failed")
            }
            let fold = (
              prefix : (T2internMatrix, T2internMatrix, T2internMatrix),
              pat : T2internWipPat,
            ) => {
              let (preP, preQ, preR) = prefix
              let u = t2intern_utility(
                env,
                t,
                prefix,
                (@list.List::singleton(pat), r_no_j_plus_q, @list.List([])),
              )
              // [[] :: preR] because the order doesn't matter, they're all
              // empty
              let prefix = (
                preP.concat(@list.List::singleton(@list.List::singleton(pat))),
                preQ.concat(@list.List::singleton(r_no_j_plus_q)),
                @list.List::cons(@list.List([]), preR),
              )
              (prefix, (pat.loc, u))
            }
            let prefix = (
              preRj,
              t2intern_map2(
                (a : @list.List[T2internWipPat], b) => a.concat(b),
                preR_no_j,
                preQ,
              ),
              @list.List::repeat(preRj.length(), @list.List([])),
            )
            let mut prefix = prefix
            let us = []
            for pat in pats {
              let (prefix_, u) = fold(prefix, pat)
              prefix = prefix_
              us.push(u)
            }
            (rj.loc, t2intern_combine_utilities(@list.List(us)))
          })
          t2intern_combine_utilities(utilities)
        }
      }
  }
}

///|
/// [warn_redundant_pattern]
let t2intern_warn_redundant_pattern : @lib.WarnMsg[Bool] = @lib.CWarnings::create(
  name="redundant-pattern",
  category=@lib.CoreCategories::ltac2(),
  partial => {
    @lib.str(
      "This " + (if partial { "pattern" } else { "clause" }) + " is redundant.",
    )
  },
)

///|
/// [check_redundant_clauses env t pats]
fn t2intern_check_redundant_clauses(
  env : TypingEnv,
  t : GlbTypexpr[Int32],
  pats : @list.List[T2internWipPat],
) -> Unit raise {
  let mut prefix : T2internMatrix = @list.List([])
  let mut dummies : T2internMatrix = @list.List([])
  for pat in pats {
    match
      t2intern_utility(
        env,
        (@list.List::singleton(t), @list.List([]), @list.List([])),
        (prefix, dummies, dummies),
        (@list.List::singleton(pat), @list.List([]), @list.List([])),
      ) {
      None => ()
      Some(Useless) => t2intern_warn_redundant_pattern.warn(false, loc?=pat.loc)
      Some(PartiallyUseless(locs)) =>
        locs.each(loc => t2intern_warn_redundant_pattern.warn(true, loc?))
    }
    prefix = prefix.concat(@list.List::singleton(@list.List::singleton(pat)))
    dummies = @list.List::cons(@list.List([]), dummies)
  }
}

// Pattern view --------------------------------------------------------------

///|
/// [glb_patexpr]
priv enum T2internGlbPatexpr {
  GEPatVar(@kernel.Name)
  GEPatRef(CtorDataForPatterns, @list.List[T2internGlbPatexpr])
}

///|
/// [HardCase]
priv suberror T2internHardCase

///|
/// [to_patexpr env pat]
fn t2intern_to_patexpr(
  env : TypingEnv,
  pat : T2internWipPat,
) -> T2internGlbPatexpr raise T2internHardCase {
  match pat.v {
    WPatVar(na) => GEPatVar(na)
    WPatRef(ctor, pl) =>
      GEPatRef(ctor, pl.map(p => t2intern_to_patexpr(env, p)))
    WPatAtm(_) | WPatOr(_) | WPatAs(_) => raise T2internHardCase
  }
}

///|
/// [pattern_kind]
priv enum T2internPatternKind {
  PKind_empty
  PKind_variant(OrTuple[@kernel.KerName])
  PKind_open
  PKind_any
}

///|
/// [get_pattern_kind env pl]
fn t2intern_get_pattern_kind(
  env : TypingEnv,
  pl : @list.List[(T2internWipPat, GlbTacexpr)],
) -> T2internPatternKind raise T2internHardCase {
  match pl {
    Empty => PKind_empty
    More(p, tail=pl) => {
      fn get_kind(
        p : (T2internWipPat, GlbTacexpr),
        pl : @list.List[(T2internWipPat, GlbTacexpr)],
      ) -> T2internPatternKind raise T2internHardCase {
        match t2intern_to_patexpr(env, p.0) {
          GEPatVar(_) =>
            match pl {
              Empty => PKind_any
              More(p, tail=pl) => get_kind(p, pl)
            }
          GEPatRef({ ctyp: Some(ctyp), cindx, .. }, _) =>
            match cindx {
              Open(_) => PKind_open
              Closed(_) => PKind_variant(Other(ctyp))
            }
          GEPatRef({ ctyp: None, cnargs: k, .. }, _) => PKind_variant(Tuple(k))
        }
      }

      get_kind(p, pl)
    }
  }
}

///|
/// [todo ()] of [to_simple_case]
fn[T] t2intern_todo() -> T raise T2internHardCase {
  raise T2internHardCase
}

///|
/// [map n is_const] of [to_simple_case]
fn[A] t2intern_get_branch(o : A?) -> A {
  match o {
    // exhaustivity check
    None => abort("Tac2intern.to_simple_case: assertion failed")
    Some(x) => x
  }
}

///|
/// [to_simple_case env ?loc (e, t) pl]: for now, patterns recognized by the
/// pattern-matching compiling are limited to depth-one where leaves are
/// either variables or catch-all.
fn t2intern_to_simple_case(
  env : TypingEnv,
  loc? : @lib.Loc,
  et : (GlbTacexpr, GlbTypexpr[Int32]),
  pl : @list.List[(T2internWipPat, GlbTacexpr)],
) -> GlbTacexpr raise {
  let (e, t) = et
  match t2intern_get_pattern_kind(env, pl) {
    PKind_any => {
      let (pat, b) = t2intern_hd(pl)
      let na = match t2intern_to_patexpr(env, pat) {
        GEPatVar(na) => na
        _ => abort("Tac2intern.to_simple_case: assertion failed")
      }
      GTacLet(false, @list.List::singleton((na, e)), b)
    }
    PKind_empty => {
      let kn = t2intern_check_elt_empty(loc, env, t)
      GTacCse(e, Other(kn), [], [])
    }
    PKind_variant(kn) => {
      let (nconst, nnonconst, arities) = match kn {
        Tuple(0) => (1, 0, @list.List::singleton(0))
        Tuple(n) => (0, 1, @list.List::singleton(n))
        Other(kn) => {
          let (_, def) = interp_type(kn)
          let galg = match def {
            GTydAlg(c) => c
            GTydRec(_) => raise T2internHardCase
            _ => abort("Tac2intern.to_simple_case: assertion failed")
          }
          let arities = galg.galg_constructors.map(c => c.2.length())
          (galg.galg_nconst, galg.galg_nnonconst, arities)
        }
      }
      let const_ : Array[GlbTacexpr?] = Array::make(nconst, None)
      let nonconst : Array[(Array[@kernel.Name], GlbTacexpr)?] = Array::make(
        nnonconst,
        None,
      )
      for branch in pl {
        let (pat, br) = branch
        match pat.v {
          WPatAtm(_) | WPatOr(_) | WPatAs(_) => raise T2internHardCase
          WPatVar(Name(_)) => t2intern_todo()
          WPatVar(Anonymous) => {
            // Fill all remaining branches
            let mut ncst = 0
            let mut narg = 0
            for arity in arities {
              if arity == 0 {
                if const_[ncst] is None {
                  const_[ncst] = Some(br)
                }
                ncst += 1
              } else {
                if nonconst[narg] is None {
                  let ids = Array::make(arity, @kernel.Name::Anonymous)
                  nonconst[narg] = Some((ids, br))
                }
                narg += 1
              }
            }
          }
          WPatRef(ctor, args) => {
            let index = match ctor.cindx {
              Closed(i) => i
              // Open in PKind_variant is forbidden by typing
              Open(_) => abort("Tac2intern.to_simple_case: assertion failed")
            }
            let get_id = (pat : T2internWipPat) => {
              match pat.v {
                WPatVar(na) => na
                _ => t2intern_todo()
              }
            }
            let ids = args.map(get_id)
            if args.is_empty() {
              if const_[index] is None {
                const_[index] = Some(br)
              }
            } else {
              let ids = ids.to_array()
              if nonconst[index] is None {
                nonconst[index] = Some((ids, br))
              }
            }
          }
        }
      }
      let const_ = const_.map(t2intern_get_branch)
      let nonconst = nonconst.map(t2intern_get_branch)
      GTacCse(e, kn, const_, nonconst)
    }
    PKind_open => {
      fn intern_branch(
        map : @sorted_map.SortedMap[
          @kernel.KerName,
          (@kernel.Name, Array[@kernel.Name], GlbTacexpr),
        ],
        pl : @list.List[(T2internWipPat, GlbTacexpr)],
      ) -> (
        @sorted_map.SortedMap[
          @kernel.KerName,
          (@kernel.Name, Array[@kernel.Name], GlbTacexpr),
        ],
        (@kernel.Name, GlbTacexpr),
      ) raise {
        match pl {
          Empty => @lib.user_err(@lib.str("Missing default case"), loc?)
          More((pat, br), tail=rem) =>
            match t2intern_to_patexpr(env, pat) {
              GEPatVar(na) => {
                let def = (na, br)
                (map, def)
              }
              GEPatRef(knc, args) => {
                let get = (p : T2internGlbPatexpr) => {
                  match p {
                    GEPatVar(na) => na
                    GEPatRef(_) => t2intern_todo()
                  }
                }
                let knc = match knc.cindx {
                  Open(knc) => knc
                  // Closed / Tuple in PKind_open is forbidden by typing
                  Closed(_) =>
                    abort("Tac2intern.to_simple_case: assertion failed")
                }
                let ids = args.map(get)
                let map = if map.contains(knc) {
                  map
                } else {
                  map.insert(knc, (Anonymous, ids.to_array(), br))
                }
                intern_branch(map, rem)
              }
            }
        }
      }

      let (map, def) = intern_branch(@sorted_map.SortedMap::empty(), pl)
      GTacWth({ opn_match: e, opn_branch: map, opn_default: def, })
    }
  }
}
