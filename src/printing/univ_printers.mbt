// Printers of universe contexts used by printing/printer.ml, ported from
// the OCaml kernel and engine: [UVars.Variance.pr], [UVars.Instance.pr],
// [UVars.UContext.pr], [UVars.AbstractContext.pr], [PConstraints.pr],
// [Univ.UnivConstraints.pr], [Sorts.ElimConstraints.pr], [Univ.Level.Set.pr],
// [Sorts.QVar.Set.pr], [Univ.ContextSet.pr] and [UnivGen.pr_sort_context].
//
// The MoonBit kernel/engine have no printers for instances and universe
// contexts; [UnivConstraints.pr], [ElimConstraints.pr], [Level.Set.pr] and
// [pr_sort_context] are the kernel/engine ones.

///|
/// [UVars.Variance.pr]
fn pr_variance(v : @kernel.Variance) -> @lib.Pp {
  match v {
    VIrrelevant => @lib.str("*")
    VCovariant => @lib.str("+")
    VInvariant => @lib.str("=")
  }
}

///|
/// [Univ.UnivConstraints.pr]
fn pr_univ_constraints(
  prl : (@kernel.Level) -> @lib.Pp,
  c : @sorted_set.SortedSet[@kernel.UnivConstraint],
) -> @lib.Pp {
  @kernel.pr_univ_constraints(prl, c)
}

///|
/// [Sorts.ElimConstraints.pr]
fn pr_elim_constraints(
  prq : @engine.QualityPrinter,
  c : @sorted_set.SortedSet[@kernel.ElimConstraint],
) -> @lib.Pp {
  @kernel.pr_elim_constraints(q => @engine.pr_quality(prq, q), c)
}

///|
/// [PConstraints.pr]
fn pr_pconstraints(
  printer : @engine.SortPrinter,
  c : @kernel.PConstraints,
) -> @lib.Pp {
  let sep = if c.elims.is_empty() || c.univs.is_empty() {
    @lib.mt()
  } else {
    @lib.pr_comma()
  }
  @lib.v(
    0,
    pr_elim_constraints(printer.prq, c.elims) +
    sep +
    pr_univ_constraints(printer.pru, c.univs),
  )
}

///|
/// [UVars.Instance.pr]
pub fn pr_instance(
  printer : @engine.SortPrinter,
  variance? : Array[@kernel.Variance],
  inst : @kernel.Instance,
) -> @lib.Pp {
  let q = inst.quals
  let u = inst.univs
  let ppu = (i : Int32, l : @kernel.Level) => {
    let v = match variance {
      None => None
      Some(va) => Some(va[i])
    }
    @lib.pr_opt_no_spc(pr_variance, v) + (printer.pru)(l)
  }
  let pq = if q.is_empty() {
    @lib.mt()
  } else {
    prvect_with_sep_r(
      () => @lib.spc(),
      (x : @kernel.Quality) => @engine.pr_quality(printer.prq, x),
      q[:],
    ) +
    @lib.strbrk(" ; ")
  }
  // [Pp.prvecti_with_sep]
  let res = []
  for i, l in u {
    let pp = if i == 0 { @lib.mt() } else { @lib.spc() }
    res.push(pp + ppu(i, l))
  }
  pq + @lib.seq(res[:])
}

///|
/// [UVars.UContext.pr]
fn pr_ucontext(
  printer : @engine.SortPrinter,
  variance? : Array[@kernel.Variance],
  uctx : @kernel.UContext,
) -> @lib.Pp {
  if uctx.is_empty() {
    @lib.mt()
  } else {
    @lib.h(pr_instance(printer, variance?, uctx.instance) + @lib.str(" | ")) +
    @lib.h(@lib.v(0, pr_pconstraints(printer, uctx.constraints)))
  }
}

///|
/// [UVars.AbstractContext.pr]
fn pr_abstract_context(
  printer : @engine.SortPrinter,
  variance? : Array[@kernel.Variance],
  ctx : @kernel.AbstractContext,
) -> @lib.Pp {
  pr_ucontext(printer, variance?, ctx.repr())
}

///|
/// [Univ.ContextSet.pr]
fn pr_context_set(
  prl : (@kernel.Level) -> @lib.Pp,
  ctx : @kernel.ContextSet,
) -> @lib.Pp {
  if ctx.is_empty() {
    @lib.mt()
  } else {
    @lib.hov(
      0,
      @lib.h(@kernel.level_set_pr(prl, ctx.levels) + @lib.str(" |")) +
      @lib.brk(1, 2) +
      @lib.h(pr_univ_constraints(prl, ctx.constraints)),
    )
  }
}

///|
/// [UnivGen.pr_sort_context]
fn pr_sort_context(
  printer : @engine.SortPrinter,
  ctx : @engine.SortContextSet,
) -> @lib.Pp {
  ctx.pr(printer)
}
