// Port of tactics/tacticals.ml: tacticals (combinators of tactics) built
// on top of the Proofview monad, with the Ltac semantics (failure levels,
// lack of progress seen as a failure by [tcl_orelse], every catching
// tactical run on each goal independently).
//
// Deviations:
// * [exception FailError of int * Pp.t Lazy.t] is the suberror
//   [FailError(Int, () -> @lib.Pp)] (the lazy message is a thunk, forced
//   at each use). Its printer (in vernac/himsg.ml upstream: "Tactic
//   failure[: msg][ (level n)].") is registered in [fn init].
// * [Exninfo.info] arguments are dropped ([?info] of [tclFAILn],
//   [tclFAIL], [tclZEROMSG]); [tcl_zeromsg ?loc] wraps the [UserError] in
//   [@lib.LocatedError] (OCaml adds the location to the info).
// * Tactic constants are functions of no argument ([tcl_idtac()]).
// * [tclEXACTLY_ONCE] passes [FailError(0, <assert false>)] as the error
//   asking for a second success: its message thunk aborts if forced, as
//   OCaml's [lazy (assert false)].
// * Physical equality tests ([sigma == sigma_initial],
//   [undefined_map extsigma != undefined_map origsigma]) are
//   [physical_equal].
// * [List.nth]/[List.firstn] failures caught by [nthDecl]/[nLastDecls] are
//   explicit length checks ([List.nth]'s [Invalid_argument] on a negative
//   index is [@clib.InvalidArgument]); [option_of_failure List.sep_last] is a match
//   on the empty list; [compute_constructor_signatures]' anomaly is an
//   [abort].
// * [check_evar_list] returns the evars in the order of OCaml's
//   [Evar.Set.fold] (increasing) consing onto the accumulator, i.e.
//   decreasing order.

///|
/// [exception FailError of int * Pp.t Lazy.t]
pub(all) suberror FailError {
  FailError(Int32, () -> @lib.Pp)
}

///|
fn init_tacticals() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      FailError(i, s) => {
        let s = s()
        Some(
          @lib.str("Tactic failure") +
          (if @lib.ismt(s) { s } else { @lib.str(": ") + s }) +
          (if i == 0 {
            @lib.str(".")
          } else {
            @lib.str(" (level ") + @lib.int(i) + @lib.str(").")
          }),
        )
      }
      _ => None
    }
  })
}

///|
/// [catch_failerror (e, info)]: fails with the level decremented if [e] is
/// an Ltac error of level > 0, succeeds otherwise.
pub fn catch_failerror(e : Error) -> @engine.Tactic[Unit] raise {
  match @lib.Loc::strip(e) {
    FailError(lvl, s) if lvl > 0 => {
      // [tclZERO ~info]: keep the location of [e]
      let e2 : Error = FailError(lvl - 1, s)
      match @lib.Loc::get_loc(e) {
        Some(loc) => @engine.tcl_zero(@lib.Loc::add_loc(e2, loc))
        None => @engine.tcl_zero(e2)
      }
    }
    _ => {
      @lib.Control::check_for_interrupt()
      @engine.tcl_unit(())
    }
  }
}

// Elimination tacticals ------------------------------------------------------

///|
/// [fix_empty_or_and_pattern nv l]
pub fn fix_empty_or_and_pattern(
  nv : Int32,
  l : @proofs.OrAndIntroPatternExpr[@proofs.DelayedOpenConstr],
) -> @proofs.OrAndIntroPatternExpr[@proofs.DelayedOpenConstr] {
  match l {
    IntroOrPattern(More(Empty, tail=Empty)) => {
      // 1- The syntax does not distinguish between "[ ]" for one clause
      // with no names and "[ ]" for no clause at all
      // 2- More generally, we admit "[ ]" for any disjunctive pattern of
      // arbitrary length
      let mut r : @list.List[@list.List[@proofs.IntroPattern]] = @list.List([])
      for _ in 0..<nv {
        r = r.prepend(@list.List([]))
      }
      IntroOrPattern(r)
    }
    _ => l
  }
}

///|
fn tacl_count_true(l : @list.List[Bool]) -> Int32 {
  let mut n = 0
  for b in l {
    if b {
      n += 1
    }
  }
  n
}

///|
/// [List.extend l a l']: [l'] completed with [a] at the positions where
/// [l] is false.
fn[A] tacl_list_extend(
  l : @list.List[Bool],
  a : A,
  l2 : @list.List[A],
) -> @list.List[A] {
  match (l, l2) {
    (More(true, tail=l), More(x, tail=l2)) =>
      tacl_list_extend(l, a, l2).prepend(x)
    (More(false, tail=l), l2) => tacl_list_extend(l, a, l2).prepend(a)
    (Empty, Empty) => @list.List([])
    _ => abort("Invalid_argument: List.extend")
  }
}

///|
fn tacl_check_or_and_pattern_size(
  loc? : @lib.Loc,
  check_and : Bool,
  names : @proofs.OrAndIntroPatternExpr[@proofs.DelayedOpenConstr],
  branchsigns : Array[@list.List[Bool]],
) -> @proofs.OrAndIntroPatternExpr[@proofs.DelayedOpenConstr] raise {
  let n = branchsigns.length()
  let msg = (p1 : Int32, p2 : Int32) => {
    @lib.strbrk("a conjunctive pattern made of ") +
    @lib.int(p1) +
    (if p1 == p2 { @lib.mt() } else { @lib.str(" or ") + @lib.int(p2) }) +
    @lib.str(" patterns")
  }
  match names {
    IntroAndPattern(l) => {
      if n != 1 {
        @lib.CErrors::user_err(
          loc?,
          @lib.str("Expects a disjunctive pattern with ") +
          @lib.int(n) +
          @lib.str(" branches."),
        )
      }
      let l2 = l.filter(p => p.v is IntroForthcoming(_))
      match l2 {
        More(hd, ..) =>
          @lib.CErrors::user_err(
            loc?=hd.loc,
            @lib.strbrk("Unexpected non atomic pattern."),
          )
        Empty => ()
      }
      if check_and {
        let p1 = tacl_count_true(branchsigns[0])
        let p2 = branchsigns[0].length()
        let p = l.length()
        if !(p == p1 || p == p2) {
          @lib.CErrors::user_err(
            loc?,
            @lib.str("Expects ") + msg(p1, p2) + @lib.str("."),
          )
        }
        if p == p1 {
          IntroAndPattern(
            tacl_list_extend(
              branchsigns[0],
              @lib.CAst::make(IntroNaming(IntroAnonymous)),
              l,
            ),
          )
        } else {
          names
        }
      } else {
        names
      }
    }
    IntroOrPattern(ll) => {
      if n != ll.length() {
        if n == 1 {
          let p1 = tacl_count_true(branchsigns[0])
          let p2 = branchsigns[0].length()
          @lib.CErrors::user_err(
            loc?,
            @lib.strbrk("Expects a disjunctive pattern with 1 branch or ") +
            msg(p1, p2) +
            @lib.str("."),
          )
        } else {
          @lib.CErrors::user_err(
            loc?,
            @lib.str("Expects a disjunctive pattern with ") +
            @lib.int(n) +
            @lib.str(" branches."),
          )
        }
      }
      names
    }
  }
}

///|
fn tacl_get_and_check_or_and_pattern_gen(
  loc? : @lib.Loc,
  check_and : Bool,
  names : @proofs.OrAndIntroPatternExpr[@proofs.DelayedOpenConstr],
  branchsigns : Array[@list.List[Bool]],
) -> Array[@proofs.IntroPatterns] raise {
  let names = tacl_check_or_and_pattern_size(
    loc?,
    check_and,
    names,
    branchsigns,
  )
  match names {
    IntroAndPattern(l) => [l]
    IntroOrPattern(l) => l.to_array()
  }
}

///|
/// [get_and_check_or_and_pattern ?loc pats branchsign]
pub fn get_and_check_or_and_pattern(
  loc? : @lib.Loc,
  names : @proofs.OrAndIntroPatternExpr[@proofs.DelayedOpenConstr],
  branchsigns : Array[@list.List[Bool]],
) -> Array[@proofs.IntroPatterns] raise {
  tacl_get_and_check_or_and_pattern_gen(loc?, true, names, branchsigns)
}

///|
/// [compute_induction_names check_and branchletsigns names]
pub fn compute_induction_names(
  check_and : Bool,
  branchletsigns : Array[@list.List[Bool]],
  names : @proofs.OrAndIntroPattern?,
) -> Array[@proofs.IntroPatterns] raise {
  match names {
    None => Array::make(branchletsigns.length(), @list.List([]))
    Some({ loc, v: names, }) => {
      let names = fix_empty_or_and_pattern(branchletsigns.length(), names)
      tacl_get_and_check_or_and_pattern_gen(
        loc?,
        check_and,
        names,
        branchletsigns,
      )
    }
  }
}

///|
fn tacl_is_recursive_argument(
  self_ : @kernel.Inductive,
  ra : @kernel.Automaton[@kernel.Recarg],
  st : Int32,
) -> Bool {
  match ra.data(st) {
    Norec | Mrec(RecArgPrim(_)) => false
    Mrec(RecArgInd(ind)) => self_ == ind
  }
}

///|
/// [compute_constructor_signatures env ~rec_flag ((ind, u))]: the let-in
/// signature of case analysis or standard induction scheme.
pub fn[U] compute_constructor_signatures(
  env : @kernel.Env,
  rec_flag~ : Bool,
  indu : (@kernel.Inductive, U),
) -> Array[@list.List[Bool]] {
  let ity = indu.0
  let (mib, mip) = @kernel.lookup_mind_specif(env, ity)
  let ra = mip.mind_automaton
  fn analrec(
    c : @list.List[@kernel.RelDecl],
    recargs : @list.List[Int32],
  ) -> @list.List[Bool] {
    match (c, recargs) {
      (More(LocalAssum(_), tail=c), More(recarg, tail=rest)) => {
        let rest = analrec(c, rest)
        if rec_flag && tacl_is_recursive_argument(ity, ra, recarg) {
          rest.prepend(true).prepend(true)
        } else {
          rest.prepend(true)
        }
      }
      (More(LocalDef(_), tail=c), rest) => analrec(c, rest).prepend(false)
      (Empty, Empty) => @list.List([])
      _ => abort("Anomaly: compute_constructor_signatures.")
    }
  }

  let nparams = mib.mind_params_ctxt.length()
  let lc = mip.mind_nf_lc.map(p => {
    // [List.skipn nparams (List.rev ctx)]: the declarations of the
    // arguments, oldest first.
    let decls = @list.List::from_iter(p.0.oldest_first().iter())
    decls.drop(nparams)
  })
  let lrecargs = ra.transitions(ra.initial())
  guard lc.length() == lrecargs.length() else {
    abort("Invalid_argument: Array.map2")
  }
  Array::makei(lc.length(), i => {
    analrec(lc[i], @list.List::from_iter(lrecargs[i].iter()))
  })
}

// Basic tacticals ------------------------------------------------------------

///|
/// [tclIDTAC]
pub fn tcl_idtac() -> @engine.Tactic[Unit] {
  @engine.tcl_unit(())
}

///|
/// [tclTHEN t1 t2]
pub fn tcl_then(
  t1 : @engine.Tactic[Unit],
  t2 : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.tcl_then(t1, t2)
}

///|
/// [tclFAILn lvl msg]: fails with an Ltac error of level [lvl].
pub fn[A] tcl_failn(lvl : Int32, msg : @lib.Pp) -> @engine.Tactic[A] {
  @engine.tcl_zero(FailError(lvl, () => msg))
}

///|
/// [tclFAIL msg]
pub fn[A] tcl_fail(msg : @lib.Pp) -> @engine.Tactic[A] {
  tcl_failn(0, msg)
}

///|
/// [tclZEROMSG ?loc msg]: fails with the user error [msg].
pub fn[A] tcl_zeromsg(loc? : @lib.Loc, msg : @lib.Pp) -> @engine.Tactic[A] {
  let err : Error = @lib.UserError(None, msg)
  match loc {
    None => @engine.tcl_zero(err)
    Some(loc) => @engine.tcl_zero(@lib.LocatedError(loc, err))
  }
}

///|
/// [tclOR t1 t2]
pub fn tcl_or(
  t1 : @engine.Tactic[Unit],
  t2 : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.tcl_independent(
    @engine.tcl_or(t1, e => @engine.tcl_then(catch_failerror(e), t2)),
  )
}

///|
/// [tclORD t1 t2]: [t2] is only computed on backtracking.
pub fn tcl_ord(
  t1 : @engine.Tactic[Unit],
  t2 : () -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.tcl_independent(
    @engine.tcl_or(t1, e => @engine.tcl_then(catch_failerror(e), t2())),
  )
}

///|
/// [tclONCE]
pub fn tcl_once(t : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  @engine.tcl_once(t)
}

///|
/// [tclEXACTLY_ONCE t]
pub fn tcl_exactly_once(t : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  @engine.tcl_exactly_once(
    FailError(0, () => abort("Assert_failure: Tacticals.tclEXACTLY_ONCE")),
    t,
  )
}

///|
/// [tclIFCATCH t tt te]
pub fn tcl_ifcatch(
  t : @engine.Tactic[Unit],
  tt : () -> @engine.Tactic[Unit] raise,
  te : () -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.tcl_independent(
    @engine.tcl_ifcatch(t, _ => tt(), e => {
      @engine.tcl_then(catch_failerror(e), te())
    }),
  )
}

///|
/// [tclORELSE0 t1 t2]: [t2] if [t1] fails (lack of progress is not a
/// failure).
pub fn tcl_orelse0(
  t1 : @engine.Tactic[Unit],
  t2 : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.tcl_independent(
    @engine.tcl_orelse(t1, e => @engine.tcl_then(catch_failerror(e), t2)),
  )
}

///|
fn[A] tacl_orelse0l(
  t1 : @engine.Tactic[A],
  t2 : @engine.Tactic[A],
) -> @engine.Tactic[@list.List[A]] {
  @engine.tcl_independentl(
    @engine.tcl_orelse(t1, e => @engine.tcl_then(catch_failerror(e), t2)),
  )
}

///|
/// [tclORELSE t1 t2]: [t2] if [t1] fails or makes no progress.
pub fn tcl_orelse(
  t1 : @engine.Tactic[Unit],
  t2 : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  tcl_orelse0(tcl_progress(t1), t2)
}

///|
fn[A] tacl_size_mismatch_handler(e : Error) -> @engine.Tactic[A] {
  match @lib.Loc::strip(e) {
    @engine.SizeMismatch(i, _) => {
      let errmsg = @lib.str("Incorrect number of goals") +
        @lib.spc() +
        @lib.str("(expected ") +
        @lib.int(i) +
        @lib.str(@clib.CString::plural(i, " tactic")) +
        @lib.str(")")
      tcl_fail(errmsg)
    }
    _ => @engine.tcl_zero(e)
  }
}

///|
/// [tclTHENS3PARTS t1 l1 repeat l2]
pub fn tcl_thens3parts(
  t1 : @engine.Tactic[Unit],
  l1 : Array[@engine.Tactic[Unit]],
  repeat : @engine.Tactic[Unit],
  l2 : Array[@engine.Tactic[Unit]],
) -> @engine.Tactic[Unit] {
  @engine.tcl_independent(
    @engine.tcl_then(
      t1,
      // converts the [SizeMismatch] error into an ltac error
      @engine.tcl_orelse(
        @engine.tcl_extend(
          @list.List::from_iter(l1.iter()),
          repeat,
          @list.List::from_iter(l2.iter()),
        ),
        e => tacl_size_mismatch_handler(e),
      ),
    ),
  )
}

///|
/// [tclTHENSFIRSTn t1 l repeat]
pub fn tcl_thensfirstn(
  t1 : @engine.Tactic[Unit],
  l : Array[@engine.Tactic[Unit]],
  repeat : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  tcl_thens3parts(t1, l, repeat, [])
}

///|
/// [tclTHENFIRSTn t1 l]
pub fn tcl_thenfirstn(
  t1 : @engine.Tactic[Unit],
  l : Array[@engine.Tactic[Unit]],
) -> @engine.Tactic[Unit] {
  tcl_thensfirstn(t1, l, @engine.tcl_unit(()))
}

///|
/// [tclTHENFIRST t1 t2]: [t2] on the first subgoal generated by [t1].
pub fn tcl_thenfirst(
  t1 : @engine.Tactic[Unit],
  t2 : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  tcl_thenfirstn(t1, [t2])
}

///|
/// [tclBINDFIRST t1 t2]
pub fn[A, B] tcl_bindfirst(
  t1 : @engine.Tactic[A],
  t2 : (A) -> @engine.Tactic[B] raise,
) -> @engine.Tactic[B] {
  @engine.tcl_bind(t1, ans => {
    @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), gls => {
      match gls {
        Empty => tcl_fail(@lib.str("Expect at least one goal."))
        More(hd, tail=tl) =>
          @engine.tcl_bind(
            @engine.tcl_then(
              @engine.PvUnsafe::tcl_setgoals(@list.List([hd])),
              t2(ans),
            ),
            ans => {
              @engine.tcl_then(
                @engine.PvUnsafe::tcl_newgoals(tl),
                @engine.tcl_unit(ans),
              )
            },
          )
      }
    })
  })
}

///|
/// [tclTHENSLASTn t1 repeat l]
pub fn tcl_thenslastn(
  t1 : @engine.Tactic[Unit],
  repeat : @engine.Tactic[Unit],
  l : Array[@engine.Tactic[Unit]],
) -> @engine.Tactic[Unit] {
  tcl_thens3parts(t1, [], repeat, l)
}

///|
/// [tclTHENLASTn t1 l]
pub fn tcl_thenlastn(
  t1 : @engine.Tactic[Unit],
  l : Array[@engine.Tactic[Unit]],
) -> @engine.Tactic[Unit] {
  tcl_thens3parts(t1, [], @engine.tcl_unit(()), l)
}

///|
/// [tclTHENLAST t1 t2]: [t2] on the last subgoal generated by [t1].
pub fn tcl_thenlast(
  t1 : @engine.Tactic[Unit],
  t2 : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  tcl_thenlastn(t1, [t2])
}

///|
/// [tclBINDLAST t1 t2]
pub fn[A, B] tcl_bindlast(
  t1 : @engine.Tactic[A],
  t2 : (A) -> @engine.Tactic[B] raise,
) -> @engine.Tactic[B] {
  @engine.tcl_bind(t1, ans => {
    @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), gls => {
      match gls {
        Empty => tcl_fail(@lib.str("Expect at least one goal."))
        _ => {
          let arr = gls.to_array()
          let last = arr[arr.length() - 1]
          let firstn = @list.List::from_iter(arr[0:arr.length() - 1].iter())
          @engine.tcl_bind(
            @engine.tcl_then(
              @engine.PvUnsafe::tcl_setgoals(@list.List([last])),
              t2(ans),
            ),
            ans => {
              @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), newgls => {
                @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
                  let firstn = @engine.PvUnsafe::undefined(sigma, firstn)
                  @engine.tcl_then(
                    @engine.PvUnsafe::tcl_setgoals(firstn.concat(newgls)),
                    @engine.tcl_unit(ans),
                  )
                })
              })
            },
          )
        }
      }
    })
  })
}

///|
/// [tclTHENS t l]: [t] then the [i]-th tactic of [l] on the [i]-th
/// subgoal.
pub fn tcl_thens(
  t : @engine.Tactic[Unit],
  l : @list.List[@engine.Tactic[Unit]],
) -> @engine.Tactic[Unit] {
  @engine.tcl_independent(
    @engine.tcl_then(
      t,
      // converts the [SizeMismatch] error into an ltac error
      @engine.tcl_orelse(@engine.tcl_dispatch(l), e => {
        tacl_size_mismatch_handler(e)
      }),
    ),
  )
}

///|
/// [tclTHENLIST l]
pub fn tcl_thenlist(
  l : @list.List[@engine.Tactic[Unit]],
) -> @engine.Tactic[Unit] {
  l.fold(init=@engine.tcl_unit(()), (acc, t) => tcl_then(acc, t))
}

///|
/// [tclMAP f [x1..xn]] builds [(f x1);(f x2);...(f xn)].
pub fn[A] tcl_map(
  tacfun : (A) -> @engine.Tactic[Unit] raise?,
  l : @list.List[A],
) -> @engine.Tactic[Unit] raise? {
  let arr = l.to_array()
  let mut acc = @engine.tcl_unit(())
  for i = arr.length() - 1; i >= 0; i = i - 1 {
    acc = tcl_then(tacfun(arr[i]), acc)
  }
  acc
}

///|
/// [tclTRY t]
pub fn tcl_try(t : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  tcl_orelse0(t, @engine.tcl_unit(()))
}

///|
/// [tclTRYb t]: like [tclTRY], returning for each goal whether [t]
/// succeeded.
pub fn tcl_tryb(t : @engine.Tactic[Unit]) -> @engine.Tactic[@list.List[Bool]] {
  tacl_orelse0l(
    @engine.tcl_then(t, @engine.tcl_unit(true)),
    @engine.tcl_unit(false),
  )
}

///|
/// [tclIFTHENELSE t1 t2 t3]
pub fn tcl_ifthenelse(
  t1 : @engine.Tactic[Unit],
  t2 : @engine.Tactic[Unit],
  t3 : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.tcl_independent(
    @engine.tcl_ifcatch(t1, _ => t2, e => {
      @engine.tcl_orelse(t3, _ => @engine.tcl_zero(e))
    }),
  )
}

///|
/// [tclIFTHENSVELSE t1 a t3]
pub fn tcl_ifthensvelse(
  t1 : @engine.Tactic[Unit],
  a : Array[@engine.Tactic[Unit]],
  t3 : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.tcl_ifcatch(
    t1,
    _ => @engine.tcl_dispatch(@list.List::from_iter(a.iter())),
    _ => t3,
  )
}

///|
fn tacl_ifthenfirstelse(
  t1 : @engine.Tactic[Unit],
  t2 : @engine.Tactic[Unit],
  t3 : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.tcl_ifcatch(
    t1,
    _ => {
      @engine.tcl_extend(@list.List([t2]), @engine.tcl_unit(()), @list.List([]))
    },
    _ => t3,
  )
}

///|
/// [tclIFTHENTRYELSEMUST t1 t2]
pub fn tcl_ifthentryelsemust(
  t1 : @engine.Tactic[Unit],
  t2 : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  tcl_ifthenelse(t1, tcl_try(t2), t2)
}

///|
/// [tclIFTHENFIRSTTRYELSEMUST t1 t2]
pub fn tcl_ifthenfirsttryelsemust(
  t1 : @engine.Tactic[Unit],
  t2 : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  tacl_ifthenfirstelse(t1, tcl_try(t2), t2)
}

///|
/// [tclFIRST l]: the first tactic of [l] that does not fail.
pub fn tcl_first(l : @list.List[@engine.Tactic[Unit]]) -> @engine.Tactic[Unit] {
  match l {
    Empty => tcl_zeromsg(@lib.str("No applicable tactic."))
    More(t, tail=rest) => tcl_orelse0(t, tcl_first(rest))
  }
}

///|
fn[A] tacl_first_progress_on(
  tac : (A) -> @engine.Tactic[Unit] raise,
  l : @list.List[A],
) -> @engine.Tactic[Unit] raise {
  match l {
    Empty => tcl_fail(@lib.str("No applicable tactic"))
    // so that returned failure is the one from last item
    More(a, tail=Empty) => tac(a)
    More(a, tail=tl) => {
      // OCaml evaluates the arguments of [tclORELSE] right to left
      let rest = tacl_first_progress_on(tac, tl)
      tcl_orelse(tac(a), rest)
    }
  }
}

///|
/// [tclDO n t]
pub fn tcl_do(n : Int32, t : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  if n < 0 {
    tcl_zeromsg(@lib.str("Wrong argument : Do needs a positive integer."))
  } else if n == 0 {
    @engine.tcl_unit(())
  } else if n == 1 {
    t
  } else {
    // Thunk to avoid stack overflow with large n
    tcl_then(t, @engine.tcl_bind(@engine.tcl_unit(()), _ => tcl_do(n - 1, t)))
  }
}

///|
fn tacl_repeat0(t : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  @engine.tcl_independent(
    @engine.tcl_ifcatch(
      t,
      _ => @engine.tcl_then(@engine.tcl_checkinterrupt(), tacl_repeat0(t)),
      e => @engine.tcl_then(catch_failerror(e), @engine.tcl_unit(())),
    ),
  )
}

///|
/// [tclREPEAT t]: repeats [t] as long as it succeeds and progresses.
pub fn tcl_repeat(t : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  tacl_repeat0(tcl_progress(t))
}

///|
fn tacl_repeat_main0(t : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  @engine.tcl_ifcatch(
    t,
    _ => @engine.tcl_tryfocus(1, 1, tacl_repeat_main0(t)),
    e => @engine.tcl_then(catch_failerror(e), @engine.tcl_unit(())),
  )
}

///|
/// [tclREPEAT_MAIN t]: repeats [t] on the first subgoal.
pub fn tcl_repeat_main(t : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  tacl_repeat_main0(tcl_progress(t))
}

///|
/// [tclCOMPLETE t]: [t], failing if goals remain.
pub fn[A] tcl_complete(t : @engine.Tactic[A]) -> @engine.Tactic[A] {
  @engine.tcl_bind(t, res => {
    @engine.tcl_then(
      @engine.tcl_independent(tcl_zeromsg(@lib.str("Proof is not complete."))),
      @engine.tcl_unit(res),
    )
  })
}

///|
/// [tclSOLVE tacl]: the first tactic of [tacl] that solves the goal.
pub fn tcl_solve(
  tacl : @list.List[@engine.Tactic[Unit]],
) -> @engine.Tactic[Unit] {
  tcl_first(tacl.map(t => tcl_complete(t)))
}

///|
/// [tclPROGRESS t]
pub fn tcl_progress(t : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  @engine.tcl_independent(@engine.tcl_progress(t))
}

// Holes ------------------------------------------------------------------------

///|
/// [check_evar_list env sigma evars origsigma]: the evars of [evars] not
/// instantiated (up to restriction) in [sigma], an extension of
/// [origsigma] whose evars are considered as "axioms".
pub fn check_evar_list(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  evars : @sorted_set.SortedSet[Int32],
  origsigma : @engine.EvarMap,
) -> @list.List[Int32] raise @library.NotFound {
  ignore(env)
  // origsigma ⊆ sigma, evars ⊆ sigma
  let mut reachable : @sorted_set.SortedSet[Int32]? = None
  let force_reachable = () => {
    match reachable {
      Some(r) => r
      None => {
        let dom = origsigma
          .undefined_map()
          .keys()
          .fold(init=@sorted_set.SortedSet::empty(), (s, k) => s.insert(k))
        let r = @engine.reachable_from_evars(sigma, dom)
        reachable = Some(r)
        r
      }
    }
  }
  fn is_undefined_up_to_restriction(
    evk : Int32,
  ) -> Int32? raise @library.NotFound {
    if origsigma.mem(evk) {
      return None
    }
    let evi = sigma.find(evk)
    match @engine.evar_body(evi) {
      EvarEmpty => Some(evk)
      EvarDefined(c) =>
        match c {
          Evar(evk2, _) => is_undefined_up_to_restriction(evk2)
          // We make the assumption that there is no way to refine an evar
          // remaining after typing from the initial term given to
          // apply/elim and co tactics, is it correct?
          _ => None
        }
    }
  }

  let mut acc = @list.List([])
  for evk in evars {
    match is_undefined_up_to_restriction(evk) {
      Some(evk2) =>
        // If [evk2] descends from [evk] which descends itself from an
        // originally undefined evar in [origsigma], it is a not a fresh
        // undefined hole from [sigma].
        if !force_reachable().contains(evk) {
          acc = acc.prepend(evk2)
        }
      None => ()
    }
  }
  acc
}

///|
fn tacl_check_evars(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  extsigma : @engine.EvarMap,
  origsigma : @engine.EvarMap,
) -> Unit raise {
  // origsigma ⊆ extsigma ⊆ sigma
  if !physical_equal(extsigma.undefined_map(), origsigma.undefined_map()) {
    let dom = extsigma
      .undefined_map()
      .keys()
      .fold(init=@sorted_set.SortedSet::empty(), (s, k) => s.insert(k))
    match check_evar_list(env, sigma, dom, origsigma) {
      Empty => ()
      More(evk, ..) => {
        let evi = sigma.find(evk)
        let (loc, _) = @engine.evar_source(evi)
        @pretyping.error_unsolvable_implicit(loc?, env, sigma, evk, None)
      }
    }
  }
}

///|
/// [tclMAPDELAYEDWITHHOLES accept_unresolved_holes l tac]
pub fn[A] tcl_mapdelayedwithholes(
  accept_unresolved_holes : Bool,
  l : @list.List[@proofs.DelayedOpen[A]],
  tac : (A) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  fn aux(l : @list.List[@proofs.DelayedOpen[A]]) -> @engine.Tactic[Unit] {
    match l {
      Empty => @engine.tcl_unit(())
      More(x, tail=l) =>
        @engine.Goal::enter(gl => {
          let env = gl.env()
          let sigma_initial = gl.sigma()
          let (sigma, x) = x(env, sigma_initial)
          @engine.tcl_bind(
            @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), tac(x)),
            _ => {
              @engine.tcl_bind(aux(l), _ => {
                if accept_unresolved_holes {
                  @engine.tcl_unit(())
                } else {
                  @engine.tcl_bind(@engine.tcl_evarmap(), sigma_final => {
                    tacl_check_evars(env, sigma_final, sigma, sigma_initial) catch {
                      e =>
                        if @lib.CErrors::noncritical(e) {
                          return @engine.tcl_zero(e)
                        } else {
                          raise e
                        }
                    }
                    @engine.tcl_unit(())
                  })
                }
              })
            },
          )
        })
    }
  }

  aux(l)
}

///|
fn tacl_with_holes_check(
  sigma_initial~ : @engine.EvarMap,
  sigma~ : @engine.EvarMap,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma_final => {
    @engine.tcl_bind(@engine.tcl_env(), env => {
      tacl_check_evars(env, sigma_final, sigma, sigma_initial) catch {
        e =>
          if @lib.CErrors::noncritical(e) {
            return @engine.tcl_zero(e)
          } else {
            raise e
          }
      }
      @engine.tcl_unit(())
    })
  })
}

///|
/// [tclRUNWITHHOLES accept_unresolved_holes tac0 tac]: [tac0 >>= tac],
/// checking (unless [accept_unresolved_holes]) that the evars created by
/// [tac0] are solved after [tac].
pub fn[A, B] tcl_runwithholes(
  accept_unresolved_holes : Bool,
  tac0 : @engine.Tactic[A],
  tac : (A) -> @engine.Tactic[B] raise,
) -> @engine.Tactic[B] {
  if accept_unresolved_holes {
    @engine.tcl_bind(tac0, tac)
  } else {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma_initial => {
      @engine.tcl_bind(tac0, v => {
        @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
          if physical_equal(sigma, sigma_initial) {
            tac(v)
          } else {
            @engine.tcl_bind(tac(v), v => {
              @engine.tcl_then(
                tacl_with_holes_check(sigma_initial~, sigma~),
                @engine.tcl_unit(v),
              )
            })
          }
        })
      })
    })
  }
}

///|
/// [tclWITHHOLES accept_unresolved_holes tac sigma]: [tac] in [sigma],
/// checking (unless [accept_unresolved_holes]) that the evars of [sigma]
/// not in the current evar map are solved by [tac].
pub fn[A] tcl_withholes(
  accept_unresolved_holes : Bool,
  tac : @engine.Tactic[A],
  sigma : @engine.EvarMap,
) -> @engine.Tactic[A] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma_initial => {
    if physical_equal(sigma, sigma_initial) {
      tac
    } else {
      @engine.tcl_then(
        @engine.PvUnsafe::tcl_evars(sigma),
        @engine.tcl_bind(tac, v => {
          @engine.tcl_then(
            if accept_unresolved_holes {
              @engine.tcl_unit(())
            } else {
              tacl_with_holes_check(sigma_initial~, sigma~)
            },
            @engine.tcl_unit(v),
          )
        }),
      )
    }
  })
}

///|
/// [tactic_of_delayed d]
pub fn[A] tactic_of_delayed(d : @proofs.DelayedOpen[A]) -> @engine.Tactic[A] {
  @engine.Goal::enter_one(loc="tactics/tacticals.ml", gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (sigma, v) = d(env, sigma)
    @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), @engine.tcl_unit(v))
  })
}

///|
/// [tclDELAYEDWITHHOLES check x tac]
pub fn[A] tcl_delayedwithholes(
  check : Bool,
  x : @proofs.DelayedOpen[A],
  tac : (A) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (sigma, x) = x(env, sigma)
    tcl_withholes(check, tac(x), sigma)
  })
}

///|
/// [tclTIMEOUT n t]
pub fn tcl_timeout(n : Int32, t : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  @engine.tcl_or(@engine.tcl_timeout(n, t), e => {
    match @lib.Loc::strip(e) {
      @engine.TacTimeout as e0 => {
        // [Exninfo.reify ()]: the location of [e] is not kept
        let msg = @lib.CErrors::print(e0)
        @engine.tcl_zero(FailError(0, () => msg))
      }
      _ => @engine.tcl_zero(e)
    }
  })
}

///|
/// [tclTIME s t]
pub fn[A] tcl_time(s : String?, t : @engine.Tactic[A]) -> @engine.Tactic[A] {
  @engine.tcl_time(s, t)
}

// Hypotheses -------------------------------------------------------------------

///|
fn tacl_nth_decl(m : Int32, gl : @engine.Goal) -> @kernel.NamedDecl raise {
  let hyps = gl.hyps()
  if m < 1 {
    // [List.nth]'s [Invalid_argument], not caught by [nthDecl]
    raise @clib.InvalidArgument("List.nth")
  }
  match hyps.nth(m - 1) {
    Some(d) => d
    None => @lib.CErrors::user_err(@lib.str("No such assumption."))
  }
}

///|
/// [nLastDecls gl n]: the [n] last hypotheses of [gl].
pub fn n_last_decls(
  gl : @engine.Goal,
  n : Int32,
) -> @list.List[@kernel.NamedDecl] raise {
  let hyps = gl.hyps()
  if n < 0 || hyps.length() < n {
    @lib.CErrors::user_err(@lib.str("Not enough hypotheses in the goal."))
  }
  hyps.take(n)
}

///|
fn tacl_nth_hyp_id(m : Int32, gl : @engine.Goal) -> String raise {
  tacl_nth_decl(m, gl).id()
}

///|
fn tacl_nth_hyp(m : Int32, gl : @engine.Goal) -> @kernel.Constr raise {
  @engine.mk_var(tacl_nth_hyp_id(m, gl))
}

///|
/// [onNthHypId m tac]
pub fn on_nth_hyp_id(
  m : Int32,
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => tac(tacl_nth_hyp_id(m, gl)))
}

///|
/// [onNthHyp m tac]
pub fn on_nth_hyp(
  m : Int32,
  tac : (@kernel.Constr) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => tac(tacl_nth_hyp(m, gl)))
}

///|
/// [onLastHypId tac]
pub fn on_last_hyp_id(
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  on_nth_hyp_id(1, tac)
}

///|
/// [onLastHyp tac]
pub fn on_last_hyp(
  tac : (@kernel.Constr) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  on_nth_hyp(1, tac)
}

///|
/// [onNthDecl m tac]
pub fn on_nth_decl(
  m : Int32,
  tac : (@kernel.NamedDecl) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    @engine.tcl_bind(@engine.tcl_unit(tacl_nth_decl(m, gl)), tac)
  })
}

///|
/// [onLastDecl tac]
pub fn on_last_decl(
  tac : (@kernel.NamedDecl) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  on_nth_decl(1, tac)
}

///|
fn tacl_n_last_hyps_id(
  gl : @engine.Goal,
  n : Int32,
) -> @list.List[String] raise {
  n_last_decls(gl, n).map(d => d.id())
}

///|
fn tacl_n_last_hyps(
  gl : @engine.Goal,
  n : Int32,
) -> @list.List[@kernel.Constr] raise {
  tacl_n_last_hyps_id(gl, n).map(id => @engine.mk_var(id))
}

///|
/// [ifOnHyp pred tac1 tac2 id]
pub fn if_on_hyp(
  pred : (@kernel.Env, @engine.EvarMap, (String, @kernel.Constr)) -> Bool raise,
  tac1 : (String) -> @engine.Tactic[Unit] raise,
  tac2 : (String) -> @engine.Tactic[Unit] raise,
  id : String,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let typ = @proofs.pf_get_hyp_typ(id, gl)
    if pred(env, sigma, (id, typ)) {
      tac1(id)
    } else {
      tac2(id)
    }
  })
}

///|
/// [onHyps find tac]
pub fn on_hyps(
  find : (@engine.Goal) -> @list.List[@kernel.NamedDecl] raise,
  tac : (@list.List[@kernel.NamedDecl]) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => tac(find(gl)))
}

///|
/// [onNLastDecls n tac]
pub fn on_n_last_decls(
  n : Int32,
  tac : (@list.List[@kernel.NamedDecl]) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  on_hyps(gl => n_last_decls(gl, n), tac)
}

///|
/// [onNLastHypsId n tac]
pub fn on_n_last_hyps_id(
  n : Int32,
  tac : (@list.List[String]) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => tac(tacl_n_last_hyps_id(gl, n)))
}

///|
/// [onNLastHyps n tac]
pub fn on_n_last_hyps(
  n : Int32,
  tac : (@list.List[@kernel.Constr]) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => tac(tacl_n_last_hyps(gl, n)))
}

///|
/// [afterHyp id tac]: [tac] applied to the hypotheses introduced after
/// [id].
pub fn after_hyp(
  id : String,
  tac : (@list.List[@kernel.NamedDecl]) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let hyps = gl.hyps()
    // [List.split_when (fun d -> Id.equal (get_id d) id) hyps]
    let rem = []
    for d in hyps {
      if d.id() == id {
        break
      }
      rem.push(d)
    }
    tac(@list.List::from_iter(rem.iter()))
  })
}

///|
fn tacl_full_goal(gl : @engine.Goal) -> @list.List[String?] {
  @proofs.pf_ids_of_hyps(gl).map(id => Some(id)).prepend(None)
}

///|
/// [tryAllHyps tac]
pub fn try_all_hyps(
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let hyps = @proofs.pf_ids_of_hyps(gl)
    tacl_first_progress_on(tac, hyps)
  })
}

///|
/// [tryAllHypsAndConcl tac]
pub fn try_all_hyps_and_concl(
  tac : (String?) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => tacl_first_progress_on(tac, tacl_full_goal(gl)))
}

///|
/// [onClause tac cl]
pub fn on_clause(
  tac : (String?) -> @engine.Tactic[Unit] raise,
  cl : @pretyping.Clause,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let hyps = @proofs.pf_ids_of_hyps(gl)
    tcl_map(tac, @pretyping.simple_clause_of(() => hyps, cl))
  })
}

///|
/// [onAllHyps tac]
pub fn on_all_hyps(
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => tcl_map(tac, @proofs.pf_ids_of_hyps(gl)))
}

///|
/// [onAllHypsAndConcl tac]
pub fn on_all_hyps_and_concl(
  tac : (String?) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => tcl_map(tac, tacl_full_goal(gl)))
}

///|
/// [pf_constr_of_global ref]: a fresh instance of [ref].
pub fn pf_constr_of_global(
  ref_ : @kernel.GlobRef,
) -> @engine.Tactic[@kernel.Constr] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    @engine.tcl_bind(@engine.tcl_env(), env => {
      let (sigma, c) = sigma.fresh_global(env, ref_)
      @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), @engine.tcl_unit(c))
    })
  })
}

///|
/// [tclTYPEOFTHEN ?refresh c tac]
pub fn tcl_typeofthen(
  refresh? : Bool,
  c : @kernel.Constr,
  tac : (@engine.EvarMap, @kernel.Constr) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (sigma, t) = @pretyping.type_of(refresh?, env, sigma, c)
    @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), tac(sigma, t))
  })
}
