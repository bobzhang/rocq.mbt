// Printers of universe contexts used by printing/printer.ml, ported from
// the OCaml kernel and engine: [UVars.Variance.pr], [UVars.Instance.pr],
// [UVars.UContext.pr], [UVars.AbstractContext.pr], [PConstraints.pr],
// [Univ.UnivConstraints.pr], [Sorts.ElimConstraints.pr], [Univ.Level.Set.pr],
// [Sorts.QVar.Set.pr], [Univ.ContextSet.pr] and [UnivGen.pr_sort_context].
//
// Deviations:
// * The MoonBit kernel/engine have no printers for instances and universe
//   contexts, and their [pr_univ_constraints] / [pr_elim_constraints] /
//   [SortContextSet::pr] lay constraints out differently from OCaml (one
//   per line, no [v 0] box, no braces around level sets). To print exactly
//   the documents of upstream [Printer], this file ports the OCaml printers
//   as private helpers of the printing package; no other package is
//   changed.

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
/// [Univ.UnivConstraint.pr_kind]
fn pr_constraint_kind(k : @kernel.ConstraintKind) -> @lib.Pp {
  match k {
    Lt => @lib.str(" < ")
    Le => @lib.str(" <= ")
    Eq => @lib.str(" = ")
  }
}

///|
/// [Univ.UnivConstraints.pr]
fn pr_univ_constraints(
  prl : (@kernel.Level) -> @lib.Pp,
  c : @sorted_set.SortedSet[@kernel.UnivConstraint],
) -> @lib.Pp {
  let elems = c.to_array()
  @lib.v(
    0,
    prvect_with_sep_r(
      () => @lib.spc(),
      (cst : @kernel.UnivConstraint) => @lib.hov(
        0,
        prl(cst.left) + pr_constraint_kind(cst.kind) + prl(cst.right),
      ),
      elems[:],
    ),
  )
}

///|
/// [Sorts.ElimConstraints.pr]
fn pr_elim_constraints(
  prq : @engine.QualityPrinter,
  c : @sorted_set.SortedSet[@kernel.ElimConstraint],
) -> @lib.Pp {
  let elems = c.to_array()
  @lib.v(
    0,
    prvect_with_sep_r(
      () => @lib.spc(),
      (cst : @kernel.ElimConstraint) => @lib.hov(
        0,
        @engine.pr_quality(prq, cst.left) +
        @lib.spc() +
        @lib.str("->") +
        @lib.spc() +
        @engine.pr_quality(prq, cst.right),
      ),
      elems[:],
    ),
  )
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
fn pr_instance(
  printer : @engine.SortPrinter,
  variance? : Array[@kernel.Variance],
  inst : @kernel.Instance,
) -> @lib.Pp {
  let q = inst.quals
  let u = inst.univs
  let ppu = (i : Int, l : @kernel.Level) => {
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
/// [Univ.Level.Set.pr] (also [Sorts.QVar.Set.pr])
fn[A] pr_braced_set(
  pr : (A) -> @lib.Pp,
  s : @sorted_set.SortedSet[A],
) -> @lib.Pp {
  let elems = s.to_array()
  @lib.hov(
    1,
    @lib.str("{") +
    prvect_with_sep_r(() => @lib.spc(), pr, elems[:]) +
    @lib.str("}"),
  )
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
      @lib.h(pr_braced_set(prl, ctx.levels) + @lib.str(" |")) +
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
  if ctx.is_empty() {
    @lib.mt()
  } else {
    let vs = if ctx.qvars.is_empty() {
      @lib.mt()
    } else {
      pr_braced_set(printer.prq.prvar, ctx.qvars) + @lib.pr_semicolon()
    }
    @lib.hov(
      0,
      @lib.h(vs + pr_braced_set(printer.pru, ctx.levels) + @lib.str(" |")) +
      @lib.brk(1, 2) +
      @lib.h(pr_pconstraints(printer, ctx.csts)),
    )
  }
}
