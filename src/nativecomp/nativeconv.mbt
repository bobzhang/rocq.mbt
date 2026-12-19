// Port of kernel/nativeconv.ml: conversion of the values computed by the
// native compiler.
//
// The universe state is generic as upstream ([S] with its comparison
// functions); a failed comparison with an error is raised as
// [ConvUnivError] and turned back into [Err(Some e)]. The warning
// [native-compiler-disabled], the fallback to the VM when the native
// compiler is disabled and the wrapper [native_conv] are in
// src/kernel/nativeconv.mbt (which this package depends on); the kernel
// reaches [kernel_native_conv] through [@kernel.native_conv_hook].

///|
priv suberror ConvFail {
  NotConv
}

///|
priv struct ConvState[S, E] {
  mut state : S
  cmp : @kernel.UniverseCompare[S, E]
  mut err : E?
}

///|
fn[S, E] ConvState::check(
  self : ConvState[S, E],
  r : Result[S, E?],
) -> Unit raise ConvFail {
  match r {
    Ok(s) => self.state = s
    Err(None) => raise NotConv
    Err(Some(e)) => {
      self.err = Some(e)
      raise NotConv
    }
  }
}

///|
priv struct Conv[S, E] {
  q : NQuery
  env : @kernel.Env
  cu : ConvState[S, E]
}

///|
fn[S, E] Conv::eta_expand_apply(
  self : Conv[S, E],
  v : NVal,
  x : NVal,
) -> NVal raise NativeError {
  // [eta_expand v] applied to [x] is [v x]
  self.q.apply(v, x)
}

///|
fn[S, E] Conv::conv_val(
  self : Conv[S, E],
  pb : @kernel.ConvPb,
  lvl : Int32,
  v1 : NVal,
  v2 : NVal,
) -> Unit raise {
  // Not as upstream, which recurses into every field of two blocks: the
  // last fields are compared by a loop, so that deep values (unary numbers,
  // lists) do not exhaust a small stack (a browser's); the comparisons are
  // the same, in the same order.
  let q = self.q
  for pb = pb, v1 = v1, v2 = v2 {
    if q.phys_equal(v1, v2) {
      break
    }
    match (q.kind_of_value(v1), q.kind_of_value(v2)) {
      (Vblock(b1), Vblock(b2)) if q.block_size(b1) > 0 => {
        let n1 = q.block_size(b1)
        let n2 = q.block_size(b2)
        if q.block_tag(b1) != q.block_tag(b2) || n1 != n2 {
          raise NotConv
        }
        for i in 0..<(n1 - 1) {
          self.conv_val(CONV, lvl, q.block_field(b1, i), q.block_field(b2, i))
        }
        continue CONV, q.block_field(b1, n1 - 1), q.block_field(b2, n1 - 1)
      }
      _ => {
        self.conv_val_node(pb, lvl, v1, v2)
        break
      }
    }
  }
}

///|
/// The cases of [conv_val] (see there).
fn[S, E] Conv::conv_val_node(
  self : Conv[S, E],
  pb : @kernel.ConvPb,
  lvl : Int32,
  v1 : NVal,
  v2 : NVal,
) -> Unit raise {
  let q = self.q
  if q.phys_equal(v1, v2) {
    return
  }
  match (q.kind_of_value(v1), q.kind_of_value(v2)) {
    (Vfun(f1), Vfun(f2)) => {
      let v = q.mk_rel_accu(lvl)
      self.conv_val(CONV, lvl + 1, q.apply(f1, v), q.apply(f2, v))
    }
    (Vfun(f1), _) => {
      let v = q.mk_rel_accu(lvl)
      self.conv_val(CONV, lvl + 1, q.apply(f1, v), self.eta_expand_apply(v2, v))
    }
    (_, Vfun(f2)) => {
      let v = q.mk_rel_accu(lvl)
      self.conv_val(CONV, lvl + 1, self.eta_expand_apply(v1, v), q.apply(f2, v))
    }
    (Vaccu(k1), Vaccu(k2)) => self.conv_accu(pb, lvl, k1, k2)
    (Vprod(_, d1, c1), Vprod(_, d2, c2)) => {
      self.conv_val(CONV, lvl, d1, d2)
      let v = q.mk_rel_accu(lvl)
      self.conv_val(pb, lvl + 1, q.apply(c1, v), q.apply(c2, v))
    }
    (Vconst(i1), Vconst(i2)) => if i1 != i2 { raise NotConv }
    (Vint64(i1), Vint64(i2)) => if i1 != i2 { raise NotConv }
    (Vfloat64(f1), Vfloat64(f2)) =>
      if !@kernel.float64_equal(f1, f2) {
        raise NotConv
      }
    (Vstring(s1), Vstring(s2)) => if s1 != s2 { raise NotConv }
    (Varray(t1), Varray(t2)) => {
      let len = q.parray_length(t1)
      if len != q.parray_length(t2) {
        raise NotConv
      }
      for i in 0..<len {
        self.conv_val(CONV, lvl, q.parray_get(t1, i), q.parray_get(t2, i))
      }
      self.conv_val(CONV, lvl, q.parray_default(t1), q.parray_default(t2))
    }
    (Vblock(b1), Vblock(b2)) => {
      let n1 = q.block_size(b1)
      let n2 = q.block_size(b2)
      if q.block_tag(b1) != q.block_tag(b2) || n1 != n2 {
        raise NotConv
      }
      for i in 0..<n1 {
        self.conv_val(CONV, lvl, q.block_field(b1, i), q.block_field(b2, i))
      }
    }
    _ => raise NotConv
  }
}

///|
fn[S, E] Conv::conv_accu(
  self : Conv[S, E],
  pb : @kernel.ConvPb,
  lvl : Int32,
  k1 : NVal,
  k2 : NVal,
) -> Unit raise {
  let q = self.q
  let n1 = q.accu_nargs(k1)
  let n2 = q.accu_nargs(k2)
  if n1 != n2 {
    raise NotConv
  }
  self.conv_atom(pb, lvl, q.atom_of_accu(k1), q.atom_of_accu(k2))
  if n1 > 0 {
    let a1 = q.accu_args(k1)
    let a2 = q.accu_args(k2)
    // upstream folds right on the reversed lists: in application order
    for i in 0..<n1 {
      self.conv_val(CONV, lvl, a1[i], a2[i])
    }
  }
}

///|
fn[S, E] Conv::conv_atom(
  self : Conv[S, E],
  pb : @kernel.ConvPb,
  lvl : Int32,
  a1 : Atom,
  a2 : Atom,
) -> Unit raise {
  let q = self.q
  let cu = self.cu
  match (a1, a2) {
    (Aevar(ev1, args1), Aevar(ev2, args2)) =>
      if ev1 == ev2 {
        for i = args1.length() - 1; i >= 0; i = i - 1 {
          self.conv_val(CONV, lvl, args1[i], args2[i])
        }
      } else {
        raise NotConv
      }
    (Arel(i1), Arel(i2)) => if i1 != i2 { raise NotConv }
    (Aind(ind1, u1), Aind(ind2, u2)) =>
      if ind1 == ind2 {
        // Aind is an accumulator but not a neutral, so we always convert at
        // a common type (after applying arguments)
        match self.env.lookup_mind(ind1.mind).mind_variance {
          None => cu.check((cu.cmp.compare_instances)(false, u1, u2, cu.state))
          Some(variances) =>
            cu.check(
              (cu.cmp.compare_cumul_instances)(pb, variances, u1, u2, cu.state),
            )
        }
      } else {
        raise NotConv
      }
    (Aconstant(c1, u1), Aconstant(c2, u2)) =>
      if c1 == c2 {
        cu.check((cu.cmp.compare_instances)(true, u1, u2, cu.state))
      } else {
        raise NotConv
      }
    (Asort(s1), Asort(s2)) =>
      cu.check((cu.cmp.compare_sorts)(pb, s1, s2, cu.state))
    (Avar(id1), Avar(id2)) => if id1 != id2 { raise NotConv }
    (Acase(sw1, ac1, p1, bs1), Acase(sw2, ac2, p2, bs2)) => {
      if sw1.asw_ind != sw2.asw_ind {
        raise NotConv
      }
      self.conv_accu(CONV, lvl, ac1, ac2)
      let tbl = sw1.asw_reloc
      self.conv_val(CONV, lvl, p1, p2)
      for i in 0..<tbl.length() {
        let (tag, arity) = tbl[i]
        let ci = if arity == 0 {
          q.mk_const(tag)
        } else {
          q.mk_block(tag, q.mk_rels_accu(lvl, arity))
        }
        let bi1 = q.apply(bs1, ci)
        let bi2 = q.apply(bs2, ci)
        self.conv_val(CONV, lvl + arity, bi1, bi2)
      }
    }
    (Afix(t1, f1, rp1, s1), Afix(t2, f2, rp2, s2)) => {
      if s1 != s2 || rp1 != rp2 {
        raise NotConv
      }
      self.conv_fix(lvl, t1, f1, t2, f2)
    }
    (Acofix(t1, f1, s1, args1), Acofix(t2, f2, s2, args2)) => {
      if s1 != s2 {
        raise NotConv
      }
      if f1.length() != f2.length() || args1.length() != args2.length() {
        raise NotConv
      }
      self.conv_fix(lvl, t1, f1, t2, f2)
      for i in 0..<args1.length() {
        self.conv_val(CONV, lvl, args1[i], args2[i])
      }
    }
    (Aproj(ind1, i1, ac1), Aproj(ind2, i2, ac2)) =>
      if ind1 == ind2 && i1 == i2 {
        self.conv_accu(CONV, lvl, ac1, ac2)
      } else {
        raise NotConv
      }
    _ => raise NotConv
  }
}

///|
fn[S, E] Conv::conv_fix(
  self : Conv[S, E],
  lvl : Int32,
  t1 : Array[NVal],
  f1 : Array[NVal],
  t2 : Array[NVal],
  f2 : Array[NVal],
) -> Unit raise {
  let q = self.q
  let len = f1.length()
  let fargs = q.mk_rels_accu(lvl, len)
  let flvl = lvl + len
  for i in 0..<len {
    self.conv_val(CONV, lvl, t1[i], t2[i])
    let fi1 = q.napply(f1[i], fargs)
    let fi2 = q.napply(f2[i], fargs)
    self.conv_val(CONV, flvl, fi1, fi2)
  }
}

///|
/// Nativeconv.native_conv_gen (when the native compiler is enabled): the
/// conversion of [t1] and [t2], closed terms.
pub fn[S, E] native_conv_gen(
  pb : @kernel.ConvPb,
  sigma : @kernel.GenlambdaEvars,
  env : @kernel.Env,
  state : S,
  cmp : @kernel.UniverseCompare[S, E],
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Result[S, E?] raise {
  let prefix = get_prefix()
  let (code, symbols, upds) = mk_conv_code(env, sigma, prefix, t1, t2)
  let bytes = compile(code, symbols)
  let inst = execute_library(prefix, bytes, symbols, upds)
  let q = NQuery::new(inst)
  let mark = q.mark()
  let cu = { state, cmp, err: None, }
  let c = { q, env, cu, }
  // Deviation: upstream starts at level 0 ("TODO change 0 when we can have
  // de Bruijn"), which confuses the binders met during the comparison with
  // the free variables of open terms (Reductionops.native_infer_conv); as
  // Vconv, start after the rel context of [env].
  let r = try {
    let rt1 = q.result(0)
    let rt2 = q.result(1)
    c.conv_val(pb, env.nb_rel(), rt1, rt2)
    Ok(cu.state)
  } catch {
    NotConv => Err(cu.err)
    e => {
      q.release(mark) catch {
        _ => ()
      }
      raise e
    }
  }
  q.release(mark)
  r
}

///|
/// The native compiler in [Nativeconv.native_conv] of the kernel
/// ([@kernel.native_conv_hook], used by [Typeops.check_cast] for
/// [NATIVEcast]): upstream's inner [native_conv_gen] at the state
/// [(universes, checked_universes)], on closed terms. Errors of the native
/// code (a trap, a stack overflow, a dead worker process) are raised, as
/// upstream's compilation and execution errors are.
fn kernel_native_conv(
  pb : @kernel.ConvPb,
  sigma : @kernel.GenlambdaEvars,
  env : @kernel.Env,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Result[Unit, Unit] raise {
  let r = native_conv_gen(
    pb,
    sigma,
    env,
    env.universes(),
    @kernel.checked_universes,
    t1,
    t2,
  ) catch {
    NativeError(_) as e if e.is_stack_overflow() => {
      // not upstream: the VM conversion (see [warn_stack_overflow])
      warn_stack_overflow.warn(())
      return @kernel.vm_conv(pb, env, t1, t2)
    }
    NativeError(s) => raise @lib.UserError(None, @lib.str(s))
    e => raise e
  }
  match r {
    Ok(_) => Ok(())
    Err(None) => Err(())
    // checked_universes cannot raise this
    Err(Some(_)) => abort("Nativeconv.native_conv: unexpected universe error")
  }
}
