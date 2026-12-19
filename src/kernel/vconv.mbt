// Port of kernel/vconv.ml: conversion test on VM values (the kernel's
// [vm_conv], used for [VMcast] and by [Reductionops.vm_infer_conv]).
//
// As in conversion.mbt, the universe state is a type parameter [S] with the
// comparison functions [UniverseCompare[S, E]]; an error payload is recorded
// in a cell before raising [NotConvertible] (upstream: the [fail] box).
//
// Deviations:
// - The comparison functions recurse on the structure of the values, as
//   upstream (the depth is bounded by the size of the normal forms
//   compared); [compare_stack] and [conv_stack] are loops.
// - The [NewProfile] wrapper of [vm_conv] is not ported.

///|
priv struct VConvBox[S, E] {
  cmp : UniverseCompare[S, E]
  err : Ref[E?]
}

///|
fn[S, E] vfail_check(
  box : VConvBox[S, E],
  r : Result[S, E?],
) -> S raise NotConvertible {
  match r {
    Ok(s) => s
    Err(None) => raise NotConvertible
    Err(Some(e)) => {
      box.err.val = Some(e)
      raise NotConvertible
    }
  }
}

///|
fn[S, E] vconvert_instances(
  box : VConvBox[S, E],
  flex~ : Bool,
  u1 : Instance,
  u2 : Instance,
  state : S,
) -> S raise NotConvertible {
  vfail_check(box, (box.cmp.compare_instances)(flex, u1, u2, state))
}

///|
fn[S, E] vconvert_inductives(
  box : VConvBox[S, E],
  pb : ConvPb,
  mib : MutualInductiveBody,
  u1 : Instance,
  u2 : Instance,
  state : S,
) -> S raise NotConvertible {
  match mib.mind_variance {
    None => vconvert_instances(box, flex=false, u1, u2, state)
    Some(variances) =>
      vfail_check(
        box,
        (box.cmp.compare_cumul_instances)(pb, variances, u1, u2, state),
      )
  }
}

///|
fn[S, E] vsort_cmp_universes(
  box : VConvBox[S, E],
  pb : ConvPb,
  s1 : Sort,
  s2 : Sort,
  state : S,
) -> S raise NotConvertible {
  vfail_check(box, (box.cmp.compare_sorts)(pb, s1, s2, state))
}

///|
/// Vconv.table_key_instance
fn table_key_instance(env : Env, k : IdKey) -> AbstractContext {
  match k {
    IdConstKey(cst) => env.constant_context(cst)
    IdRelKey(_) | IdVarKey(_) | IdEvarKey(_) => empty_abstract_context
  }
}

///|
/// Vconv.compare_zipper
fn compare_zipper(z1 : VZipper, z2 : VZipper) -> Bool {
  match (z1, z2) {
    (VZapp(args1), VZapp(args2)) => vm_nargs(args1) == vm_nargs(args2)
    (VZfix(_, args1), VZfix(_, args2)) => vm_nargs(args1) == vm_nargs(args2)
    (VZswitch(_), VZswitch(_)) | (VZproj(_), VZproj(_)) => true
    _ => false
  }
}

///|
/// Vconv.compare_stack
fn vcompare_stack(
  stk1 : @list.List[VZipper],
  stk2 : @list.List[VZipper],
) -> Bool {
  let mut stk1 = stk1
  let mut stk2 = stk2
  while true {
    match (stk1, stk2) {
      (Empty, Empty) => return true
      (More(z1, tail=s1), More(z2, tail=s2)) =>
        if compare_zipper(z1, z2) {
          stk1 = s1
          stk2 = s2
        } else {
          return false
        }
      _ => return false
    }
  }
  false
}

///|
/// Vconv.equiv_id_key
fn equiv_id_key(k1 : IdKey, k2 : IdKey) -> Bool {
  match (k1, k2) {
    (IdConstKey(c1), IdConstKey(c2)) => c1 == c2
    (IdVarKey(id1), IdVarKey(id2)) => id1 == id2
    (IdRelKey(n1), IdRelKey(n2)) => n1 == n2
    (IdEvarKey(e1), IdEvarKey(e2)) => e1 == e2
    _ => false
  }
}

///|
/// Vconv.conv_vect
fn[S] conv_vect(
  fconv : (Value, Value, S) -> S raise,
  vect1 : Array[Value],
  vect2 : Array[Value],
  cu : S,
) -> S raise {
  let n = vect1.length()
  if n == vect2.length() {
    let mut cu = cu
    for i in 0..<n {
      cu = fconv(vect1[i], vect2[i], cu)
    }
    cu
  } else {
    raise NotConvertible
  }
}

///|
/// Vconv.conv_val
fn[S, E] conv_val(
  box : VConvBox[S, E],
  env : Env,
  pb : ConvPb,
  k : Int32,
  v1 : Value,
  v2 : Value,
  cu : S,
) -> S raise {
  // Not as upstream, which recurses into every field of two blocks (the
  // case [Vblock] of [conv_whd]): the last fields are compared by a loop,
  // so that deep values (unary numbers, lists) do not exhaust a small stack
  // (a browser's); the comparisons are the same, in the same order.
  for pb = pb, v1 = v1, v2 = v2, cu = cu {
    if physical_equal(v1, v2) {
      break cu
    }
    let whd1 = vm_whd_val(v1)
    let whd2 = vm_whd_val(v2)
    match (whd1, whd2) {
      (Vblock(b1), Vblock(b2)) if bsize(b1) > 0 => {
        let sz = bsize(b1)
        if btag(b1) != btag(b2) || sz != bsize(b2) {
          raise NotConvertible
        }
        let mut cu = cu
        for i in 0..<(sz - 1) {
          cu = conv_val(box, env, CONV, k, bfield(b1, i), bfield(b2, i), cu)
        }
        continue CONV, bfield(b1, sz - 1), bfield(b2, sz - 1), cu
      }
      _ => break conv_whd(box, env, pb, k, whd1, whd2, cu)
    }
  }
}

///|
/// Vconv.conv_whd
fn[S, E] conv_whd(
  box : VConvBox[S, E],
  env : Env,
  pb : ConvPb,
  k : Int32,
  whd1 : VKind,
  whd2 : VKind,
  cu : S,
) -> S raise {
  match (whd1, whd2) {
    (Vprod(p1), Vprod(p2)) => {
      let cu = conv_val(box, env, CONV, k, vm_dom(p1), vm_dom(p2), cu)
      conv_fun(box, env, pb, k, vm_codom(p1), vm_codom(p2), cu)
    }
    (Vfun(f1), Vfun(f2)) => conv_fun(box, env, CONV, k, f1, f2, cu)
    (Vfix(f1, None), Vfix(f2, None)) => conv_fix(box, env, k, f1, f2, cu)
    (Vfix(f1, Some(args1)), Vfix(f2, Some(args2))) =>
      if vm_nargs(args1) != vm_nargs(args2) {
        raise NotConvertible
      } else {
        conv_arguments(
          box,
          env,
          k,
          args1,
          args2,
          conv_fix(box, env, k, f1, f2, cu),
        )
      }
    (Vcofix(cf1, _, None), Vcofix(cf2, _, None)) =>
      conv_cofix(box, env, k, cf1, cf2, cu)
    (Vcofix(cf1, _, Some(args1)), Vcofix(cf2, _, Some(args2))) =>
      if vm_nargs(args1) != vm_nargs(args2) {
        raise NotConvertible
      } else {
        conv_arguments(
          box,
          env,
          k,
          args1,
          args2,
          conv_cofix(box, env, k, cf1, cf2, cu),
        )
      }
    (Vconst(i1), Vconst(i2)) => if i1 == i2 { cu } else { raise NotConvertible }
    (Vblock(b1), Vblock(b2)) => {
      let tag1 = btag(b1)
      let tag2 = btag(b2)
      let sz = bsize(b1)
      if tag1 == tag2 && sz == bsize(b2) {
        let mut cu = cu
        for i in 0..<sz {
          cu = conv_val(box, env, CONV, k, bfield(b1, i), bfield(b2, i), cu)
        }
        cu
      } else {
        raise NotConvertible
      }
    }
    (Vfloat64(f1), Vfloat64(f2)) =>
      if float64_equal(float64_of_float(f1), float64_of_float(f2)) {
        cu
      } else {
        raise NotConvertible
      }
    (Vstring(s1), Vstring(s2)) =>
      if pstring_equal(s1, s2) {
        cu
      } else {
        raise NotConvertible
      }
    (Varray(t1), Varray(t2)) => {
      if physical_equal(t1, t2) {
        return cu
      }
      let n = t1.length_int()
      if n != t2.length_int() {
        raise NotConvertible
      }
      // Parray.fold_left2
      let (a1, d1) = t1.to_array()
      let (a2, d2) = t2.to_array()
      let mut cu = cu
      for i in 0..<n {
        cu = conv_val(box, env, CONV, k, a1[i], a2[i], cu)
      }
      conv_val(box, env, CONV, k, d1, d2, cu)
    }
    (Vaccu(a1, stk1), Vaccu(a2, stk2)) =>
      conv_atom(box, env, pb, k, a1, stk1, a2, stk2, cu)
    (Vfun(_), _) | (_, Vfun(_)) =>
      // on the fly eta expansion
      conv_val(
        box,
        env,
        CONV,
        k + 1,
        apply_whd(k, whd1),
        apply_whd(k, whd2),
        cu,
      )
    _ => raise NotConvertible
  }
}

///|
/// Vconv.conv_atom
fn[S, E] conv_atom(
  box : VConvBox[S, E],
  env : Env,
  pb : ConvPb,
  k : Int32,
  a1 : Atom,
  stk1 : @list.List[VZipper],
  a2 : Atom,
  stk2 : @list.List[VZipper],
  cu : S,
) -> S raise {
  match (a1, a2) {
    (Aind(ind1), Aind(ind2)) =>
      if ind1 == ind2 && vcompare_stack(stk1, stk2) {
        let mib = env.lookup_mind(ind1.mind)
        if inductive_polymorphic_context(mib).is_constant() {
          conv_stack(box, env, k, stk1, stk2, cu)
        } else {
          match (stk1, stk2) {
            (More(VZapp(args1), tail=stk1p), More(VZapp(args2), tail=stk2p)) => {
              guard 0 < vm_nargs(args1) && 0 < vm_nargs(args2) else {
                abort("Vconv.conv_atom")
              }
              let u1 = uni_instance(vm_arg(args1, 0))
              let u2 = uni_instance(vm_arg(args2, 0))
              // Aind is an accumulator but not a neutral, so we always
              // convert at a common type (after applying arguments).
              let cu = vconvert_inductives(box, pb, mib, u1, u2, cu)
              conv_arguments(
                box,
                env,
                from=1,
                k,
                args1,
                args2,
                conv_stack(box, env, k, stk1p, stk2p, cu),
              )
            }
            _ => abort("Vconv.conv_atom: ill-typed problem")
          }
        }
      } else {
        raise NotConvertible
      }
    (Aid(ik1), Aid(ik2)) =>
      if equiv_id_key(ik1, ik2) && vcompare_stack(stk1, stk2) {
        if table_key_instance(env, ik1).is_constant() {
          conv_stack(box, env, k, stk1, stk2, cu)
        } else {
          match (stk1, stk2) {
            (More(VZapp(args1), tail=stk1p), More(VZapp(args2), tail=stk2p)) => {
              guard 0 < vm_nargs(args1) && 0 < vm_nargs(args2) else {
                abort("Vconv.conv_atom")
              }
              let u1 = uni_instance(vm_arg(args1, 0))
              let u2 = uni_instance(vm_arg(args2, 0))
              let cu = vconvert_instances(box, flex=false, u1, u2, cu)
              conv_arguments(
                box,
                env,
                from=1,
                k,
                args1,
                args2,
                conv_stack(box, env, k, stk1p, stk2p, cu),
              )
            }
            _ => abort("Vconv.conv_atom: ill-typed problem")
          }
        }
      } else {
        raise NotConvertible
      }
    (Asort(s1), Asort(s2)) => vsort_cmp_universes(box, pb, s1, s2, cu)
    _ => raise NotConvertible
  }
}

///|
/// Vconv.conv_stack
fn[S, E] conv_stack(
  box : VConvBox[S, E],
  env : Env,
  k : Int32,
  stk1 : @list.List[VZipper],
  stk2 : @list.List[VZipper],
  cu : S,
) -> S raise {
  let mut stk1 = stk1
  let mut stk2 = stk2
  let mut cu = cu
  while true {
    match (stk1, stk2) {
      (Empty, Empty) => return cu
      (More(VZapp(args1), tail=s1), More(VZapp(args2), tail=s2)) => {
        cu = conv_arguments(box, env, k, args1, args2, cu)
        stk1 = s1
        stk2 = s2
      }
      (More(VZfix(f1, args1), tail=s1), More(VZfix(f2, args2), tail=s2)) => {
        cu = conv_arguments(
          box,
          env,
          k,
          args1,
          args2,
          conv_fix(box, env, k, f1, f2, cu),
        )
        stk1 = s1
        stk2 = s2
      }
      (More(VZswitch(sw1), tail=s1), More(VZswitch(sw2), tail=s2)) =>
        if check_switch(sw1, sw2) {
          let vt1 = type_of_switch(sw1)
          let vt2 = type_of_switch(sw2)
          cu = conv_val(box, env, CONV, k, vt1, vt2, cu)
          let b1 = branch_of_switch(k, sw1)
          let b2 = branch_of_switch(k, sw2)
          for i in 0..<b1.length() {
            cu = conv_val(box, env, CONV, k + b1[i].0, b1[i].1, b2[i].1, cu)
          }
          stk1 = s1
          stk2 = s2
        } else {
          raise NotConvertible
        }
      (More(VZproj(p1), tail=s1), More(VZproj(p2), tail=s2)) =>
        if p1 == p2 {
          stk1 = s1
          stk2 = s2
        } else {
          raise NotConvertible
        }
      _ => raise NotConvertible
    }
  }
  cu
}

///|
/// Vconv.conv_fun
fn[S, E] conv_fun(
  box : VConvBox[S, E],
  env : Env,
  pb : ConvPb,
  k : Int32,
  f1 : Value,
  f2 : Value,
  cu : S,
) -> S raise {
  if physical_equal(f1, f2) {
    cu
  } else {
    let (arity, b1, b2) = decompose_vfun2(k, f1, f2)
    conv_val(box, env, pb, k + arity, b1, b2, cu)
  }
}

///|
/// Vconv.conv_fix
fn[S, E] conv_fix(
  box : VConvBox[S, E],
  env : Env,
  k : Int32,
  f1 : Value,
  f2 : Value,
  cu : S,
) -> S raise {
  if physical_equal(f1, f2) || same_fix(f1, f2) {
    cu
  } else if vm_check_fix(f1, f2) {
    let (bf1, tf1) = reduce_fix(k, f1)
    let (bf2, tf2) = reduce_fix(k, f2)
    let cu = conv_vect(
      (v1, v2, cu) => conv_val(box, env, CONV, k, v1, v2, cu),
      tf1,
      tf2,
      cu,
    )
    conv_vect(
      (v1, v2, cu) => conv_fun(box, env, CONV, k + tf1.length(), v1, v2, cu),
      bf1,
      bf2,
      cu,
    )
  } else {
    raise NotConvertible
  }
}

///|
/// [f1 == f2] on fixpoint pointers (the same block at the same offset).
fn same_fix(f1 : Value, f2 : Value) -> Bool {
  match (f1, f2) {
    (VFix(b1, i1), VFix(b2, i2)) => physical_equal(b1, b2) && i1 == i2
    _ => false
  }
}

///|
/// Vconv.conv_cofix
fn[S, E] conv_cofix(
  box : VConvBox[S, E],
  env : Env,
  k : Int32,
  cf1 : Value,
  cf2 : Value,
  cu : S,
) -> S raise {
  if physical_equal(cf1, cf2) || same_closure_value(cf1, cf2) {
    cu
  } else if vm_check_cofix(cf1, cf2) {
    let (bcf1, tcf1) = reduce_cofix(k, cf1)
    let (bcf2, tcf2) = reduce_cofix(k, cf2)
    let cu = conv_vect(
      (v1, v2, cu) => conv_val(box, env, CONV, k, v1, v2, cu),
      tcf1,
      tcf2,
      cu,
    )
    conv_vect(
      (v1, v2, cu) => conv_val(box, env, CONV, k + tcf1.length(), v1, v2, cu),
      bcf1,
      bcf2,
      cu,
    )
  } else {
    raise NotConvertible
  }
}

///|
/// [v1 == v2] on closures.
fn same_closure_value(v1 : Value, v2 : Value) -> Bool {
  match (v1, v2) {
    (VClos(c1), VClos(c2)) => physical_equal(c1, c2)
    _ => false
  }
}

///|
/// Vconv.conv_arguments
fn[S, E] conv_arguments(
  box : VConvBox[S, E],
  env : Env,
  from~ : Int32 = 0,
  k : Int32,
  args1 : Value,
  args2 : Value,
  cu : S,
) -> S raise {
  if physical_equal(args1, args2) || same_closure_value(args1, args2) {
    cu
  } else {
    let n = vm_nargs(args1)
    if n == vm_nargs(args2) {
      let mut cu = cu
      for i in from..<n {
        cu = conv_val(box, env, CONV, k, vm_arg(args1, i), vm_arg(args2, i), cu)
      }
      cu
    } else {
      raise NotConvertible
    }
  }
}

///|
/// Vconv.warn_bytecode_compiler_failed
let warn_bytecode_compiler_failed : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="bytecode-compiler-failed",
  category=@lib.CoreCategories::bytecode_compiler(),
  fn(_) {
    @lib.strbrk("Bytecode compiler failed, ") +
    @lib.strbrk("falling back to standard conversion.")
  },
)

///|
/// Vconv.vm_conv_gen
pub fn[S, E] vm_conv_gen(
  cv_pb : ConvPb,
  sigma : GenlambdaEvars,
  env : Env,
  state : S,
  cmp : UniverseCompare[S, E],
  t1 : Constr,
  t2 : Constr,
) -> Result[S, E?] raise {
  if !env.typing_flags().enable_VM {
    return generic_conv(
      cv_pb,
      l2r=false,
      transparent_state_full,
      env,
      evars=sigma.evars_val,
      state,
      cmp,
      t1,
      t2,
    )
  }
  let box : VConvBox[S, E] = { cmp, err: Ref(None), }
  try {
    // Is it more efficient to share here?
    let v1 = vm_val_of_constr(share=true, env, sigma, t1)
    let v2 = vm_val_of_constr(share=true, env, sigma, t2)
    Ok(conv_val(box, env, cv_pb, env.nb_rel(), v1, v2, state))
  } catch {
    NotConvertible =>
      match box.err.val {
        None => Err(None)
        Some(e) => Err(Some(e))
      }
    @clib.NotFound | @clib.InvalidArgument(_) | CompileError(_) => {
      warn_bytecode_compiler_failed.warn(())
      generic_conv(
        cv_pb,
        l2r=false,
        transparent_state_full,
        env,
        evars=sigma.evars_val,
        state,
        cmp,
        t1,
        t2,
      )
    }
    e => raise e
  }
}

///|
/// Vconv.vm_conv
pub fn vm_conv(
  cv_pb : ConvPb,
  env : Env,
  t1 : Constr,
  t2 : Constr,
) -> Result[Unit, Unit] raise {
  let univs = env.universes()
  let b = if cv_pb == CUMUL {
    leq_constr_univs(univs, t1, t2)
  } else {
    eq_constr_univs(univs, t1, t2)
  }
  if b {
    Ok(())
  } else {
    match
      vm_conv_gen(
        cv_pb,
        empty_evars(env),
        env,
        univs,
        checked_universes,
        t1,
        t2,
      ) {
      Ok(_) => Ok(())
      Err(None) => Err(())
      Err(Some(_)) => abort("Vconv.vm_conv: unexpected universe error")
    }
  }
}
