// Error-polymorphic versions of the list combinators of src/lib/pp.mbt
// ([Pp.prlist], [prlist_with_sep], [pr_enum], [prvect_with_sep], ...), as
// in src/printing/pp_raise.mbt (private there): the printers of this
// package raise, while the combinators of src/lib take non-raising
// functions. These helpers compute exactly the same documents, applying the
// element printer in the same (left-to-right) order as OCaml's [List.map].

///|
fn[A] pp_map_list(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> Array[@lib.Pp] raise? {
  let res = []
  for x in l {
    res.push(pr(x))
  }
  res
}

///|
fn pp_insert_seps(
  es : ArrayView[@lib.Pp],
  sep : @lib.Pp,
  lastsep : @lib.Pp,
) -> @lib.Pp {
  match es {
    [] => @lib.mt()
    [e] => e
    [h, e] => h + lastsep + e
    [h, .. t] => h + sep + pp_insert_seps(t, sep, lastsep)
  }
}

///|
/// [Pp.prlist_sep_lastsep]
fn[A] prlist_sep_lastsep_r(
  no_empty : Bool,
  sep_thunk : () -> @lib.Pp,
  lastsep_thunk : () -> @lib.Pp,
  elem : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let sep = sep_thunk()
  let lastsep = lastsep_thunk()
  let elems = pp_map_list(elem, l)
  let filtered = if no_empty {
    elems.filter(e => !@lib.ismt(e))
  } else {
    elems
  }
  pp_insert_seps(filtered[:], sep, lastsep)
}

///|
/// [Pp.prlist]
fn[A] prlist_r(pr : (A) -> @lib.Pp raise?, l : @list.List[A]) -> @lib.Pp raise? {
  let elems = pp_map_list(pr, l)
  @lib.seq(elems[:])
}

///|
/// [Pp.prlist_with_sep]
fn[A] prlist_with_sep_r(
  sep : () -> @lib.Pp,
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  prlist_sep_lastsep_r(false, sep, sep, pr, l)
}

///|
/// [Pp.pr_sequence]
fn[A] pr_sequence_r(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  prlist_sep_lastsep_r(true, @lib.spc, @lib.spc, pr, l)
}

///|
/// [Pp.prvect_with_sep]
fn[A] prvect_with_sep_r(
  sep : () -> @lib.Pp,
  elem : (A) -> @lib.Pp raise?,
  v : ArrayView[A],
) -> @lib.Pp raise? {
  let res = []
  for i, x in v {
    let pp = if i == 0 { @lib.mt() } else { sep() }
    res.push(pp + elem(x))
  }
  @lib.seq(res[:])
}

///|
/// [Pp.pr_opt_no_spc]
fn[A] pr_opt_no_spc_r(
  pr : (A) -> @lib.Pp raise?,
  x : A?,
) -> @lib.Pp raise? {
  match x {
    None => @lib.mt()
    Some(x) => pr(x)
  }
}

///|
/// [Pp.pr_enum]
fn[A] pr_enum_r(pr : (A) -> @lib.Pp raise?, l : @list.List[A]) -> @lib.Pp raise? {
  prlist_sep_lastsep_r(
    true,
    @lib.pr_comma,
    () => @lib.str(" and") + @lib.spc(),
    pr,
    l,
  )
}

// Raising copies of src/proofs' Miscprint printers (as in
// src/plugins/ltac/pptactic.mbt, private there): same documents, same
// evaluation order.

///|
/// [Miscprint.pr_intro_pattern prc]
fn[A] misc_pr_intro_pattern(
  prc : (A) -> @lib.Pp raise,
  pat : @lib.CAst[@proofs.IntroPatternExpr[A]],
) -> @lib.Pp raise {
  match pat.v {
    IntroForthcoming(true) => @lib.str("*")
    IntroForthcoming(false) => @lib.str("**")
    IntroNaming(p) => @proofs.pr_intro_pattern_naming(p)
    IntroAction(p) => misc_pr_intro_pattern_action(prc, p)
  }
}

///|
/// [Miscprint.pr_intro_pattern_action prc]
fn[A] misc_pr_intro_pattern_action(
  prc : (A) -> @lib.Pp raise,
  p : @proofs.IntroPatternActionExpr[A],
) -> @lib.Pp raise {
  match p {
    IntroWildcard => @lib.str("_")
    IntroOrAndPattern(pll) => misc_pr_or_and_intro_pattern(prc, pll)
    IntroInjection(pl) => {
      let ppl = prlist_with_sep_r(
        @lib.spc,
        x => misc_pr_intro_pattern(prc, x),
        pl,
      )
      @lib.str("[=") + @lib.hv(0, ppl) + @lib.str("]")
    }
    IntroApplyOn(c, pat) => {
      let pc = prc(c.v)
      let ppat = misc_pr_intro_pattern(prc, pat)
      ppat + @lib.str("%") + pc
    }
    IntroRewrite(true) => @lib.str("->")
    IntroRewrite(false) => @lib.str("<-")
  }
}

///|
/// [Miscprint.pr_or_and_intro_pattern prc]
fn[A] misc_pr_or_and_intro_pattern(
  prc : (A) -> @lib.Pp raise,
  p : @proofs.OrAndIntroPatternExpr[A],
) -> @lib.Pp raise {
  match p {
    IntroAndPattern(pl) => {
      let ppl = prlist_with_sep_r(
        @lib.pr_comma,
        x => misc_pr_intro_pattern(prc, x),
        pl,
      )
      @lib.str("(") + @lib.hv(0, ppl) + @lib.str(")")
    }
    IntroOrPattern(pll) => {
      let ppll = prlist_with_sep_r(
        @lib.pr_bar,
        pl => {
          prlist_with_sep_r(
            @lib.spc,
            x => misc_pr_intro_pattern(prc, x),
            pl,
          )
        },
        pll,
      )
      @lib.str("[") + @lib.hv(0, ppll) + @lib.str("]")
    }
  }
}

///|
/// [Miscprint.pr_binding prc]
fn[A] misc_pr_binding(
  prc : (A) -> @lib.Pp raise,
  b : @lib.CAst[(@proofs.QuantifiedHypothesis, A)],
) -> @lib.Pp raise {
  match b.v {
    (NamedHyp(id), c) => {
      let pc = prc(c)
      @lib.hov(1, @printing.pr_id(id.v) + @lib.str(" :=") + @lib.spc() + pc)
    }
    (AnonHyp(n), c) => {
      let pc = prc(c)
      @lib.hov(1, @lib.int(n) + @lib.str(" :=") + @lib.spc() + pc)
    }
  }
}

///|
/// [Miscprint.pr_bindings prc prlc]
fn[A] misc_pr_bindings(
  prc : (A) -> @lib.Pp raise,
  prlc : (A) -> @lib.Pp raise,
  b : @proofs.Bindings[A],
) -> @lib.Pp raise {
  match b {
    ImplicitBindings(l) => {
      let pl = pr_sequence_r(prc, l)
      @lib.brk(1, 1) + @lib.str("with") + @lib.brk(1, 1) + pl
    }
    ExplicitBindings(l) => {
      let pl = pr_sequence_r(
        b => {
          let pb = misc_pr_binding(prlc, b)
          @lib.str("(") + pb + @lib.str(")")
        },
        l,
      )
      @lib.brk(1, 1) + @lib.str("with") + @lib.brk(1, 1) + pl
    }
    NoBindings => @lib.mt()
  }
}

///|
/// [Miscprint.pr_with_bindings prc prlc]
fn[A] misc_pr_with_bindings(
  prc : (A) -> @lib.Pp raise,
  prlc : (A) -> @lib.Pp raise,
  cbl : (A, @proofs.Bindings[A]),
) -> @lib.Pp raise {
  let (c, bl) = cbl
  // OCaml evaluates the right operand of [++] first
  let pbl = misc_pr_bindings(prc, prlc, bl)
  @lib.hov(1, prc(c) + pbl)
}
