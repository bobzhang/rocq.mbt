// Port of tactics/ppred.ml: printing of reduction expressions.
//
// Deviations:
// * Printers raise (as the printers of src/printing do): the element
//   printers given to [pr_short_red_flag] and [pr_red_flag] are
//   error-polymorphic ([raise?]); [pr_with_occurrences] raises itself
//   (see below) and takes raising printers; the tuples of printers
//   of [pr_red_expr] / [pr_red_expr_env] hold raising closures. The
//   [keyword] printer does not raise. The list combinators of [@lib.Pp] take
//   non-raising functions, so the private [ppred_prlist*] helpers apply the
//   element printer left to right, as OCaml's [Pp.prlist*] do, and build the
//   same documents.
// * Where OCaml evaluates both operands of [++] and both may raise, the
//   right operand is computed first, as OCaml does (e.g. the occurrence
//   part of [simpl] is printed before the flags, so a [ComplexRedFlag] is
//   only raised if printing the occurrences succeeded).
// * The private exception [ComplexRedFlag] is the private suberror
//   [PpredComplexRedFlag]; as in OCaml it escapes [pr_short_red_flag] and
//   the [Simpl] case of [pr_red_expr].
// * [failwith "pr_with_occurrences: no occurrences"] raises
//   [Failure("pr_with_occurrences: no occurrences")].

///|
/// [exception ComplexRedFlag]
priv suberror PpredComplexRedFlag

///|
/// [prlist_with_sep sep pr l] with a raising element printer.
fn[A] ppred_prlist_with_sep(
  sep : () -> @lib.Pp,
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let elems = []
  for x in l {
    elems.push(pr(x))
  }
  @lib.prlist_with_sep(sep, x => x, @list.List(elems))
}

///|
/// [prlist pr l] with a raising element printer.
fn[A] ppred_prlist(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let elems = []
  for x in l {
    elems.push(pr(x))
  }
  @lib.prlist(x => x, @list.List(elems))
}

///|
/// [pr_with_occurrences prvar pr keyword (occs, c)]
pub fn[V, A] pr_with_occurrences(
  prvar : (V) -> @lib.Pp raise,
  pr : (A) -> @lib.Pp raise,
  keyword : (String) -> @lib.Pp,
  occs_c : (@pretyping.OccurrencesGen[V], A),
) -> @lib.Pp raise {
  let (occs, c) = occs_c
  match occs {
    AtLeastOneOccurrence => {
      let kw = keyword("at")
      @lib.hov(1, pr(c) + @lib.spc() + kw + @lib.str(" +"))
    }
    AllOccurrences => pr(c)
    NoOccurrences => raise Failure("pr_with_occurrences: no occurrences")
    OnlyOccurrences(nl) => {
      let pnl = @lib.hov(0, ppred_prlist_with_sep(@lib.spc, prvar, nl))
      let kw = keyword("at")
      @lib.hov(1, pr(c) + @lib.spc() + kw + @lib.spc() + pnl)
    }
    AllOccurrencesBut(nl) => {
      let pnl = @lib.hov(0, ppred_prlist_with_sep(@lib.spc, prvar, nl))
      let kw = keyword("at")
      @lib.hov(1, pr(c) + @lib.spc() + kw + @lib.str(" - ") + pnl)
    }
  }
}

///|
/// [pr_short_red_flag pr r]: raises the private [ComplexRedFlag] if the
/// flags cannot be printed in the short form.
pub fn[A] pr_short_red_flag(
  pr : (A) -> @lib.Pp raise?,
  r : GlobRedFlag[A],
) -> @lib.Pp raise {
  if !r.r_beta || !r.r_match || !r.r_fix || !r.r_cofix || !r.r_zeta {
    raise PpredComplexRedFlag
  } else if r.r_const.is_empty() {
    if r.r_delta {
      @lib.mt()
    } else {
      raise PpredComplexRedFlag
    }
  } else {
    let consts = @lib.hov(
      0,
      @lib.str("[") +
      ppred_prlist_with_sep(@lib.spc, pr, r.r_const) +
      @lib.str("]"),
    )
    (if r.r_delta { @lib.str("-") } else { @lib.mt() }) + consts
  }
}

///|
/// [pr_red_flag pr r]
pub fn[A] pr_red_flag(
  pr : (A) -> @lib.Pp raise?,
  r : GlobRedFlag[A],
) -> @lib.Pp raise {
  pr_short_red_flag(pr, r) catch {
    PpredComplexRedFlag => {
      let pdelta = if r.r_const.is_empty() {
        if r.r_delta {
          @lib.pr_arg(@lib.str, "delta")
        } else {
          @lib.mt()
        }
      } else {
        let consts = @lib.hov(
          0,
          @lib.str("[") +
          ppred_prlist_with_sep(@lib.spc, pr, r.r_const) +
          @lib.str("]"),
        )
        @lib.pr_arg(@lib.str, "delta ") +
        (if r.r_delta { @lib.str("-") } else { @lib.mt() }) +
        consts
      }
      (if r.r_beta { @lib.pr_arg(@lib.str, "beta") } else { @lib.mt() }) +
      (if r.r_match && r.r_fix && r.r_cofix {
        @lib.pr_arg(@lib.str, "iota")
      } else {
        (if r.r_match { @lib.pr_arg(@lib.str, "match") } else { @lib.mt() }) +
        (if r.r_fix { @lib.pr_arg(@lib.str, "fix") } else { @lib.mt() }) +
        (if r.r_cofix { @lib.pr_arg(@lib.str, "cofix") } else { @lib.mt() })
      }) +
      (if r.r_zeta { @lib.pr_arg(@lib.str, "zeta") } else { @lib.mt() }) +
      pdelta
    }
    e => raise e
  }
}

///|
/// [pr_union pr1 pr2]
fn[A, B] ppred_pr_union(
  pr1 : (A) -> @lib.Pp raise?,
  pr2 : (B) -> @lib.Pp raise?,
  u : @clib.Union[A, B],
) -> @lib.Pp raise? {
  match u {
    Inl(a) => pr1(a)
    Inr(b) => pr2(b)
  }
}

///|
/// [pr_opt (pr_with_occurrences prvar (pr_union pr_ref pr_pattern) keyword) o]
fn[B, C, V] ppred_pr_context(
  prvar : (V) -> @lib.Pp raise,
  pr_ref : (B) -> @lib.Pp raise,
  pr_pattern : (C) -> @lib.Pp raise,
  keyword : (String) -> @lib.Pp,
  o : RedContext[B, C, V],
) -> @lib.Pp raise {
  match o {
    None => @lib.mt()
    Some(x) =>
      @lib.spc() +
      pr_with_occurrences(
        prvar,
        (u : @clib.Union[B, C]) => ppred_pr_union(pr_ref, pr_pattern, u),
        keyword,
        x,
      )
  }
}

///|
/// [pr_red_expr (pr_constr, pr_lconstr, pr_ref, pr_pattern, prvar, pruser)
/// keyword e]
pub fn[A, B, C, V, U] pr_red_expr(
  prs : (
    (A) -> @lib.Pp raise,
    (A) -> @lib.Pp raise,
    (B) -> @lib.Pp raise,
    (C) -> @lib.Pp raise,
    (V) -> @lib.Pp raise,
    (U) -> @lib.Pp raise,
  ),
  keyword : (String) -> @lib.Pp,
  e : RedExprGen[A, B, C, V, U],
) -> @lib.Pp raise {
  let (pr_constr, _pr_lconstr, pr_ref, pr_pattern, prvar, pruser) = prs
  match e {
    Red => keyword("red")
    Hnf => keyword("hnf")
    Simpl(f, o) => {
      let po = ppred_pr_context(prvar, pr_ref, pr_pattern, keyword, o)
      let pf = pr_short_red_flag(pr_ref, f)
      keyword("simpl") + pf + po
    }
    Cbv(f) =>
      if f.r_beta &&
        f.r_match &&
        f.r_fix &&
        f.r_cofix &&
        f.r_zeta &&
        f.r_delta &&
        f.r_const.is_empty() {
        keyword("compute")
      } else {
        let pf = pr_red_flag(pr_ref, f)
        @lib.hov(1, keyword("cbv") + pf)
      }
    Lazy(f) => {
      let pf = pr_red_flag(pr_ref, f)
      @lib.hov(1, keyword("lazy") + pf)
    }
    Cbn(f) => {
      let pf = pr_red_flag(pr_ref, f)
      @lib.hov(1, keyword("cbn") + pf)
    }
    Unfold(l) => {
      let pl = ppred_prlist_with_sep(
        @lib.pr_comma,
        (x : (@pretyping.OccurrencesGen[V], B)) => {
          pr_with_occurrences(prvar, pr_ref, keyword, x)
        },
        l,
      )
      @lib.hov(1, keyword("unfold") + @lib.spc() + pl)
    }
    Fold(l) => {
      let pl = ppred_prlist((x : A) => @lib.spc() + pr_constr(x), l)
      @lib.hov(1, keyword("fold") + pl)
    }
    Pattern(l) => {
      let pl = ppred_prlist_with_sep(
        @lib.pr_comma,
        (x : (@pretyping.OccurrencesGen[V], A)) => {
          pr_with_occurrences(prvar, pr_constr, keyword, x)
        },
        l,
      )
      @lib.hov(1, keyword("pattern") + @lib.spc() + pl)
    }
    ExtraRedExpr(s) => @lib.str(s)
    CbvVm(o) => {
      let po = ppred_pr_context(prvar, pr_ref, pr_pattern, keyword, o)
      keyword("vm_compute") + po
    }
    CbvNative(o) => {
      let po = ppred_pr_context(prvar, pr_ref, pr_pattern, keyword, o)
      keyword("native_compute") + po
    }
    UserRed(usr) => pruser(usr)
  }
}

///|
/// [pr_red_expr_env env sigma (pr_constr, pr_lconstr, pr_ref, pr_pattern,
/// prvar, pruser) keyword e]: as [pr_red_expr], applying the printers to
/// [env] and [sigma] first.
pub fn[E, S, A, B, C, V, U] pr_red_expr_env(
  env : E,
  sigma : S,
  prs : (
    (E, S, A) -> @lib.Pp raise,
    (E, S, A) -> @lib.Pp raise,
    (B) -> @lib.Pp raise,
    (E, S, C) -> @lib.Pp raise,
    (V) -> @lib.Pp raise,
    (E, S, U) -> @lib.Pp raise,
  ),
  keyword : (String) -> @lib.Pp,
  e : RedExprGen[A, B, C, V, U],
) -> @lib.Pp raise {
  let (pr_constr, pr_lconstr, pr_ref, pr_pattern, prvar, pruser) = prs
  pr_red_expr(
    (
      (x : A) => pr_constr(env, sigma, x),
      (x : A) => pr_lconstr(env, sigma, x),
      pr_ref,
      (x : C) => pr_pattern(env, sigma, x),
      prvar,
      (x : U) => pruser(env, sigma, x),
    ),
    keyword,
    e,
  )
}
