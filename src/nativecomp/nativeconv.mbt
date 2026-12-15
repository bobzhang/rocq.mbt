// Port of kernel/nativeconv.ml: conversion of the values computed by the
// native compiler.
//
// The universe state is generic as upstream ([S] with its comparison
// functions); a failed comparison with an error is raised as
// [ConvUnivError] and turned back into [Err(Some e)].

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
fn[S, E] ConvState::check(self : ConvState[S, E], r : Result[S, E?]) -> Unit raise ConvFail {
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
fn[S, E] Conv::eta_expand_apply(self : Conv[S, E], v : NVal, x : NVal) -> NVal raise NativeError {
  // [eta_expand v] applied to [x] is [v x]
  self.q.apply(v, x)
}

///|
fn[S, E] Conv::conv_val(
  self : Conv[S, E],
  pb : @kernel.ConvPb,
  lvl : Int,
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
  lvl : Int,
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
  lvl : Int,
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
  lvl : Int,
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
  let rt1 = q.result(0)
  let rt2 = q.result(1)
  let cu = { state, cmp, err: None }
  let c = { q, env, cu }
  // TODO change 0 when we can have de Bruijn
  let r = try {
    c.conv_val(pb, 0, rt1, rt2)
    Ok(cu.state)
  } catch {
    NotConv => Err(cu.err)
    e => {
      q.release(mark)
      raise e
    }
  }
  q.release(mark)
  r
}

///|
/// Nativeconv.native_conv (kernel): conversion against the universe graph.
pub fn native_conv(
  pb : @kernel.ConvPb,
  sigma : @kernel.GenlambdaEvars,
  env : @kernel.Env,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool raise {
  let univs = env.universes()
  let b = if pb == CUMUL {
    @kernel.leq_constr_univs(univs, t1, t2)
  } else {
    @kernel.eq_constr_univs(univs, t1, t2)
  }
  if b {
    return true
  }
  let t1 = @kernel.it_mk_lambda_or_letin(t1, env.rel_context())
  let t2 = @kernel.it_mk_lambda_or_letin(t2, env.rel_context())
  native_conv_gen(pb, sigma, env, univs, @kernel.checked_universes, t1, t2)
  is Ok(_)
}

///|
/// [Nativeconv.w_native_disabled] (looked up by name by the other users of
/// the warning, e.g. src/tactics/redexpr.mbt and src/sysinit/coqinit.mbt).
pub let w_native_disabled : @lib.Warning = match
  @lib.CWarnings::get_warning("native-compiler-disabled") {
  There(w) => w
  _ =>
    @lib.CWarnings::create_warning(
      from=[@lib.CoreCategories::native_compiler()],
      name="native-compiler-disabled",
    )
}

///|
/// [Nativeconv.warn_no_native_compiler]
pub let warn_no_native_compiler : @lib.WarnMsg[Unit] = @lib.CWarnings::create_in(
  w_native_disabled,
  _ => @lib.strbrk("Native compiler is disabled,") +
    @lib.strbrk(" falling back to VM conversion test."),
)

///|
/// Not upstream: the native code failed (e.g. its stack overflowed); the
/// kernel then decides the conversion with its own (trusted) algorithm.
let warn_native_conv_failed : @lib.WarnMsg[String] = @lib.CWarnings::create_in(
  w_native_disabled,
  s => @lib.strbrk("Native conversion test failed (") +
    @lib.str(s) +
    @lib.strbrk("), falling back to the default conversion test."),
)

///|
/// The NATIVEcast conversion of the kernel ([Typeops.check_cast]):
/// [Nativeconv.native_conv CUMUL (Genlambda.empty_evars env) env].
/// Without the native compiler in the typing flags, it warns and uses the
/// default conversion (there is no VM conversion yet: see PORTING.md).
fn kernel_native_conv(
  env : @kernel.Env,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool {
  if !env.typing_flags().enable_native_compiler {
    // the kernel's errors are type errors: a warning turned into an error
    // cannot be raised from here and is dropped
    warn_no_native_compiler.warn(()) catch {
      _ => ()
    }
    return @kernel.default_conv(CUMUL, env, t1, t2)
  }
  native_conv(CUMUL, @kernel.empty_evars(env), env, t1, t2) catch {
    e => {
      warn_native_conv_failed.warn("\{e}") catch {
        _ => ()
      }
      @kernel.default_conv(CUMUL, env, t1, t2)
    }
  }
}
