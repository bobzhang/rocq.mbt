// Port of tactics/redops.ml: building reduction flags from red atoms, and
// mapping reduction expressions.
//
// Deviations:
// * [Util.List.union (=)] is the private [redops_union_consts], with the
//   same result order as [CList.union] (the elements of [l1] that are not
//   in [l2], in order, followed by [l2]); it needs [A : Eq].
// * [map_red_expr_gen f g h i] takes error-polymorphic callbacks
//   ([raise?]): [Redexpr.subst_red_expr] passes the raising
//   [Patternops.subst_pattern]. The arguments of the [Simpl] constructor are
//   mapped right to left, as OCaml evaluates them.

///|
/// [union_consts l1 l2] (= [Util.List.union (=) l1 l2])
fn[A : Eq] redops_union_consts(
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> @list.List[A] {
  match l1 {
    Empty => l2
    More(a, tail=l) =>
      if l2.contains(a) {
        redops_union_consts(l, l2)
      } else {
        redops_union_consts(l, l2).prepend(a)
      }
  }
}

///|
/// [all_flags]
pub fn[A] all_flags() -> GlobRedFlag[A] {
  {
    r_beta: true,
    r_match: true,
    r_fix: true,
    r_cofix: true,
    r_zeta: true,
    r_delta: true,
    r_const: @list.List([]),
    r_strength: Norm,
  }
}

///|
/// The inner [make_red_flag] of redops.ml.
fn[A : Eq] redops_make_red_flag0(
  l : @list.List[RedAtom[A]],
) -> GlobRedFlag[A] raise @lib.UserError {
  let mut red : GlobRedFlag[A] = {
    r_beta: false,
    r_match: false,
    r_fix: false,
    r_cofix: false,
    r_zeta: false,
    r_delta: false,
    r_const: @list.List([]),
    r_strength: Norm,
  }
  for f in l {
    red = match f {
      FHead => { ..red, r_strength: Head, }
      FBeta => { ..red, r_beta: true, }
      FMatch => { ..red, r_match: true, }
      FFix => { ..red, r_fix: true, }
      FCofix => { ..red, r_cofix: true, }
      FZeta => { ..red, r_zeta: true, }
      FConst(l) => {
        if red.r_delta {
          @lib.CErrors::user_err(
            @lib.str(
              "Cannot set both constants to unfold and constants not to unfold",
            ),
          )
        }
        { ..red, r_const: redops_union_consts(red.r_const, l), }
      }
      FDeltaBut(l) => {
        if !red.r_const.is_empty() && !red.r_delta {
          @lib.CErrors::user_err(
            @lib.str(
              "Cannot set both constants to unfold and constants not to unfold",
            ),
          )
        }
        { ..red, r_const: redops_union_consts(red.r_const, l), r_delta: true, }
      }
    }
  }
  red
}

///|
/// [make_red_flag]
pub fn[A : Eq] make_red_flag(
  l : @list.List[RedAtom[A]],
) -> GlobRedFlag[A] raise @lib.UserError {
  match l {
    More(FHead, tail=Empty) => { ..all_flags(), r_strength: Head, }
    l => redops_make_red_flag0(l)
  }
}

///|
/// [map_flags f flags]
fn[A, B] redops_map_flags(
  f : (A) -> B raise?,
  flags : GlobRedFlag[A],
) -> GlobRedFlag[B] raise? {
  {
    r_strength: flags.r_strength,
    r_beta: flags.r_beta,
    r_match: flags.r_match,
    r_fix: flags.r_fix,
    r_cofix: flags.r_cofix,
    r_zeta: flags.r_zeta,
    r_delta: flags.r_delta,
    r_const: flags.r_const.map(f),
  }
}

///|
/// [map_occs f (occ, e)]
fn[O, A, B] redops_map_occs(
  f : (A) -> B raise?,
  oe : (@pretyping.OccurrencesGen[O], A),
) -> (@pretyping.OccurrencesGen[O], B) raise? {
  (oe.0, f(oe.1))
}

///|
/// [Option.map (map_occs (Util.map_union g h)) o]
fn[O, B1, B2, C1, C2] redops_map_context(
  g : (B1) -> B2 raise?,
  h : (C1) -> C2 raise?,
  o : RedContext[B1, C1, O],
) -> RedContext[B2, C2, O] raise? {
  match o {
    None => None
    Some((occ, u)) => {
      let u2 : @clib.Union[B2, C2] = match u {
        Inl(b) => Inl(g(b))
        Inr(c) => Inr(h(c))
      }
      Some((occ, u2))
    }
  }
}

///|
/// [map_red_expr_gen f g h i]: maps the terms, references, patterns and
/// user payloads of a reduction expression.
pub fn[A1, A2, B1, B2, C1, C2, O, D1, D2] map_red_expr_gen(
  f : (A1) -> A2 raise?,
  g : (B1) -> B2 raise?,
  h : (C1) -> C2 raise?,
  i : (D1) -> D2 raise?,
  e : RedExprGen[A1, B1, C1, O, D1],
) -> RedExprGen[A2, B2, C2, O, D2] raise? {
  match e {
    Fold(l) => Fold(l.map(f))
    Pattern(occs_l) => Pattern(occs_l.map(x => redops_map_occs(f, x)))
    Simpl(flags, occs_o) => {
      let occs_o = redops_map_context(g, h, occs_o)
      Simpl(redops_map_flags(g, flags), occs_o)
    }
    Unfold(occs_l) => Unfold(occs_l.map(x => redops_map_occs(g, x)))
    Cbv(flags) => Cbv(redops_map_flags(g, flags))
    Lazy(flags) => Lazy(redops_map_flags(g, flags))
    CbvVm(occs_o) => CbvVm(redops_map_context(g, h, occs_o))
    CbvNative(occs_o) => CbvNative(redops_map_context(g, h, occs_o))
    Cbn(flags) => Cbn(redops_map_flags(g, flags))
    ExtraRedExpr(s) => ExtraRedExpr(s)
    Red => Red
    Hnf => Hnf
    UserRed(usr) => UserRed(i(usr))
  }
}
