// Port of proofs/miscprint.ml: printing of introduction patterns and
// bindings.

///|
/// Miscprint.pr_intro_pattern
pub fn[A] pr_intro_pattern(
  prc : (A) -> @lib.Pp,
  pat : @lib.CAst[IntroPatternExpr[A]],
) -> @lib.Pp {
  match pat.v {
    IntroForthcoming(true) => @lib.str("*")
    IntroForthcoming(false) => @lib.str("**")
    IntroNaming(p) => pr_intro_pattern_naming(p)
    IntroAction(p) => pr_intro_pattern_action(prc, p)
  }
}

///|
/// Miscprint.pr_intro_pattern_naming
pub fn pr_intro_pattern_naming(p : @engine.IntroPatternNamingExpr) -> @lib.Pp {
  match p {
    IntroIdentifier(id) => @lib.str(id)
    IntroFresh(id) => @lib.str("?") + @lib.str(id)
    IntroAnonymous => @lib.str("?")
  }
}

///|
fn[A] pr_intro_pattern_action(
  prc : (A) -> @lib.Pp,
  p : IntroPatternActionExpr[A],
) -> @lib.Pp {
  match p {
    IntroWildcard => @lib.str("_")
    IntroOrAndPattern(pll) => pr_or_and_intro_pattern(prc, pll)
    IntroInjection(pl) =>
      @lib.str("[=") +
      @lib.hv(
        0,
        @lib.prlist_with_sep(@lib.spc, x => pr_intro_pattern(prc, x), pl),
      ) +
      @lib.str("]")
    IntroApplyOn(c, pat) =>
      pr_intro_pattern(prc, pat) + @lib.str("%") + prc(c.v)
    IntroRewrite(true) => @lib.str("->")
    IntroRewrite(false) => @lib.str("<-")
  }
}

///|
/// Miscprint.pr_or_and_intro_pattern
pub fn[A] pr_or_and_intro_pattern(
  prc : (A) -> @lib.Pp,
  p : OrAndIntroPatternExpr[A],
) -> @lib.Pp {
  match p {
    IntroAndPattern(pl) =>
      @lib.str("(") +
      @lib.hv(
        0,
        @lib.prlist_with_sep(@lib.pr_comma, x => pr_intro_pattern(prc, x), pl),
      ) +
      @lib.str(")")
    IntroOrPattern(pll) =>
      @lib.str("[") +
      @lib.hv(
        0,
        @lib.prlist_with_sep(
          @lib.pr_bar,
          pl => {
            @lib.prlist_with_sep(@lib.spc, x => pr_intro_pattern(prc, x), pl)
          },
          pll,
        ),
      ) +
      @lib.str("]")
  }
}

///|
/// Printing of bindings
fn[A] pr_binding(
  prc : (A) -> @lib.Pp,
  b : @lib.CAst[(QuantifiedHypothesis, A)],
) -> @lib.Pp {
  match b.v {
    (NamedHyp(id), c) =>
      @lib.hov(1, @lib.str(id.v) + @lib.str(" :=") + @lib.spc() + prc(c))
    (AnonHyp(n), c) =>
      @lib.hov(1, @lib.int(n) + @lib.str(" :=") + @lib.spc() + prc(c))
  }
}

///|
/// Miscprint.pr_bindings
pub fn[A] pr_bindings(
  prc : (A) -> @lib.Pp,
  prlc : (A) -> @lib.Pp,
  b : Bindings[A],
) -> @lib.Pp {
  match b {
    ImplicitBindings(l) =>
      @lib.brk(1, 1) +
      @lib.str("with") +
      @lib.brk(1, 1) +
      @lib.pr_sequence(prc, l)
    ExplicitBindings(l) =>
      @lib.brk(1, 1) +
      @lib.str("with") +
      @lib.brk(1, 1) +
      @lib.pr_sequence(
        b => @lib.str("(") + pr_binding(prlc, b) + @lib.str(")"),
        l,
      )
    NoBindings => @lib.mt()
  }
}

///|
/// Miscprint.pr_bindings_no_with
pub fn[A] pr_bindings_no_with(
  prc : (A) -> @lib.Pp,
  prlc : (A) -> @lib.Pp,
  b : Bindings[A],
) -> @lib.Pp {
  match b {
    ImplicitBindings(l) =>
      @lib.brk(0, 1) + @lib.prlist_with_sep(@lib.spc, prc, l)
    ExplicitBindings(l) =>
      @lib.brk(0, 1) +
      @lib.prlist_with_sep(
        @lib.spc,
        b => @lib.str("(") + pr_binding(prlc, b) + @lib.str(")"),
        l,
      )
    NoBindings => @lib.mt()
  }
}

///|
/// Miscprint.pr_with_bindings
pub fn[A] pr_with_bindings(
  prc : (A) -> @lib.Pp,
  prlc : (A) -> @lib.Pp,
  cbl : (A, Bindings[A]),
) -> @lib.Pp {
  let (c, bl) = cbl
  @lib.hov(1, prc(c) + pr_bindings(prc, prlc, bl))
}
