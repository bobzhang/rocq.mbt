// Port of kernel/vm.ml: applying VM values, used by the readback of values
// (Vnorm) and the conversion test on values (Vconv).
//
// The upstream functions push onto the global VM stack and call the
// interpreter; so do these (vminterp.mbt). [apply_stack] is a loop.

///|
let popstop_tbl : Ref[Array[Int32]] = Ref(Array::makei(30, mk_pop_stop_code))

///|
/// Vm.popstop_code
fn popstop_code(i : Int32) -> Int32 {
  let len = popstop_tbl.val.length()
  if i < len {
    popstop_tbl.val[i]
  } else {
    let old = popstop_tbl.val
    popstop_tbl.val = Array::makei(i + 10, j => {
      if j < len {
        old[j]
      } else {
        mk_pop_stop_code(j)
      }
    })
    popstop_tbl.val[i]
  }
}

///|
/// Vm.stop
let vm_stop : Int32 = popstop_code(0)

///|
/// Vm.apply_arguments: apply a value to arguments contained in [vargs].
pub fn apply_arguments(vf : Value, vargs : Value) -> Value raise @lib.Break {
  let n = vm_nargs(vargs)
  if n == 0 {
    vf
  } else {
    vm_push_ra(vm_stop)
    vm_push_arguments(vargs)
    vm_interp(fun_code(vf), vf, vf, n - 1)
  }
}

///|
/// Vm.apply_varray: apply value [vf] to an array of argument values.
pub fn apply_varray(
  vf : Value,
  varray : FixedArray[Value],
) -> Value raise @lib.Break {
  let n = varray.length()
  if n == 0 {
    vf
  } else {
    vm_push_ra(vm_stop)
    // The fun code of [vf] will make sure we have enough stack, so we put 0
    // here.
    vm_push_vstack(varray, 0)
    vm_interp(fun_code(vf), vf, vf, n - 1)
  }
}

///|
/// Vm.mkrel_vstack
fn mkrel_vstack(k : Int32, arity : Int32) -> FixedArray[Value] {
  let max = k + arity - 1
  FixedArray::makei(arity, i => val_of_rel(max - i))
}

///|
/// Vm.reduce_fun
pub fn reduce_fun(k : Int32, vf : Value) -> Value raise @lib.Break {
  let vargs = mkrel_vstack(k, 1)
  apply_varray(vf, vargs)
}

///|
/// Vm.decompose_vfun2
pub fn decompose_vfun2(
  k : Int32,
  vf1 : Value,
  vf2 : Value,
) -> (Int32, Value, Value) raise @lib.Break {
  let a1 = closure_arity(vf1)
  let a2 = closure_arity(vf2)
  let arity = if a1 < a2 { a1 } else { a2 }
  guard 0 < arity else { abort("Vm.decompose_vfun2") }
  let vargs = mkrel_vstack(k, arity)
  let v1 = apply_varray(vf1, vargs)
  let v2 = apply_varray(vf2, vargs)
  (arity, v1, v2)
}

///|
/// Vm.reduce_fix
pub fn reduce_fix(
  k : Int32,
  vf : Value,
) -> (Array[Value], Array[Value]) raise @lib.Break {
  let fb = first_fix(vf)
  // computing types
  let fc_typ = fix_types(fb)
  let ndef = fc_typ.length()
  let et = fix_env(fb)
  let ftyp = []
  for c in fc_typ {
    ftyp.push(vm_interp(c, crazy_val, et, 0))
  }
  // Construction of the environment of fix bodies
  (mk_fix_body(k, ndef, fb), ftyp)
}

///|
/// Vm.reduce_cofix
pub fn reduce_cofix(
  k : Int32,
  vcf : Value,
) -> (Array[Value], Array[Value]) raise @lib.Break {
  let fc_typ = cofix_types(vcf)
  let ndef = fc_typ.length()
  // Evaluate types
  let ftyp = []
  for c in fc_typ {
    ftyp.push(vm_interp(c, crazy_val, vcf, 0))
  }
  // Construction of the environment of cofix bodies
  (mk_cofix_body(apply_varray, k, ndef, vcf), ftyp)
}

///|
/// Vm.type_of_switch
pub fn type_of_switch(sw : VSwitchRec) -> Value raise @lib.Break {
  // The fun code of types will make sure we have enough stack, so we put 0
  // here.
  vm_push_vstack(sw.sw_stk, 0)
  vm_interp(sw.sw_type_code, crazy_val, sw.sw_env, 0)
}

///|
/// Vm.apply_switch
pub fn apply_switch(sw : VSwitchRec, arg : Value) -> Value raise @lib.Break {
  let tc = sw.sw_annot.tailcall
  if tc {
    vm_push_ra(vm_stop)
    vm_push_vstack(sw.sw_stk, sw.sw_annot.max_stack_size)
  } else {
    vm_push_vstack(sw.sw_stk, sw.sw_annot.max_stack_size)
    vm_push_ra(popstop_code(sw.sw_stk.length()))
  }
  vm_interp(sw.sw_code, arg, sw.sw_env, 0)
}

///|
/// Vm.branch_of_switch
pub fn branch_of_switch(
  k : Int32,
  sw : VSwitchRec,
) -> Array[(Int32, Value)] raise @lib.Break {
  let res = []
  for ta in sw.sw_annot.rtbl {
    let arg = branch_arg(k, ta)
    let v = apply_switch(sw, arg)
    res.push((ta.1, v))
  }
  res
}

///|
/// Vm.apply_stack: apply the term represented by [a] under stack [stk] to
/// argument [v] (t = a stk --> t v).
pub fn apply_stack(
  a : Value,
  stk : @list.List[VZipper],
  v : Value,
) -> Value raise @lib.Break {
  let mut a = a
  let mut stk = stk
  while true {
    match stk {
      Empty => return apply_varray(a, [v])
      More(VZapp(args), tail=s) => {
        a = apply_arguments(a, args)
        stk = s
      }
      More(VZproj(kn), tail=s) => {
        a = val_of_proj(kn, a)
        stk = s
      }
      More(VZfix(f, args), tail=s) =>
        match s {
          More(VZapp(args1), tail=s1) => {
            vm_push_ra(vm_stop)
            vm_push_arguments(args1)
            vm_push_val(a)
            vm_push_arguments(args)
            a = vm_interp(fun_code(f), f, f, vm_nargs(args) + vm_nargs(args1))
            stk = s1
          }
          _ => {
            vm_push_ra(vm_stop)
            vm_push_val(a)
            vm_push_arguments(args)
            a = vm_interp(fun_code(f), f, f, vm_nargs(args))
            stk = s
          }
        }
      More(VZswitch(sw), tail=s) => {
        a = apply_switch(sw, a)
        stk = s
      }
    }
  }
  abort("unreachable")
}

///|
/// Vm.apply_whd
pub fn apply_whd(k : Int32, whd : VKind) -> Value raise @lib.Break {
  let v = val_of_rel(k)
  match whd {
    Vprod(_) | Vconst(_) | Vblock(_) | Vfloat64(_) | Vstring(_) | Varray(_) =>
      abort("Vm.apply_whd")
    Vfun(f) => reduce_fun(k, f)
    Vfix(f, None) => {
      vm_push_ra(vm_stop)
      vm_push_val(v)
      vm_interp(fun_code(f), f, f, 0)
    }
    Vfix(f, Some(args)) => {
      vm_push_ra(vm_stop)
      vm_push_val(v)
      vm_push_arguments(args)
      vm_interp(fun_code(f), f, f, vm_nargs(args))
    }
    Vcofix(_, to_up, _) => {
      vm_push_ra(vm_stop)
      vm_push_val(v)
      vm_interp(fun_code(to_up), to_up, to_up, 0)
    }
    Vaccu(a, stk) => apply_stack(val_of_atom(a), stk, v)
  }
}
