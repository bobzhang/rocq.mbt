// Port of the bytecode interpreter of the VM: kernel/byterun/rocq_interp.c,
// with the stack management of rocq_memory.c (init_rocq_vm,
// realloc_rocq_stack), the uint63 operations of rocq_uint63_native.h and
// the float operations of rocq_float64.c.
//
// The interpreter is one loop over the words of the code arena
// (vmvalues.mbt) with the registers of the upstream machine: [pc] (an index
// into the arena), [sp] (an index into the stack, which grows downward as
// upstream), [accu], [env] and [extra_args]. As upstream, the stack holds
// values, return addresses ([VInt(pc)], StoreRA) and saved [extra_args]
// ([VInt(n)], Val_long) interleaved, so that the frames built by
// PUSH_RETADDR/APPLY and read by RETURN/GRAB/RESTART/ACCUMULATE/MAKEACCU are
// exactly the upstream ones; every instruction is a transcription of the
// corresponding [Instruct] case (the fallthroughs and [goto]s become shared
// code or a re-dispatch). The VM stack is global (rocq_sp, rocq_stack_high)
// and is shared by the nested calls of [vm_interprete] made by Vm, as
// upstream.
//
// Deviations:
// - Values are the enum of vmvalues.mbt rather than OCaml blocks: an infix
//   pointer [env + k * 3 words] into a fixpoint block is [VFix(b, i + k)];
//   GRABREC's "point rocq_env at the free variables" moves the environment
//   to the last function of the block ([VFix(b, n - 1)]), which is the
//   pointer upstream computes (its fields 2, 3, ... are the free variables).
// - The OCaml callbacks of CHECKCAMLCALL* (Parray and Pstring operations)
//   are called directly: their global-table slot holds [VInt(k)] with [k]
//   the index of [Vmsymtable.eval_caml_prim]. SUBSTINSTANCE calls
//   [subst_instance_instance] directly.
// - The OCaml primitive [Parray.copy] also turns the blocks of array
//   literals (built with the memory layout of [Parray.t], see
//   vmbytegen.mbt) into primitive arrays.
// - CHECKNEXT{UP,DOWN}FLOATINPLACE allocate a new float instead of
//   overwriting the (fresh, unshared) boxed float in the accumulator.
// - There is no garbage collector to interact with; [check_stack] polls
//   [Control.check_for_interrupt] where upstream processes pending OCaml
//   signals, and on an interruption the stack is reset (as upstream does
//   with [Handle_potential_exception]).
// - Uint63 and Float64 operations reuse the kernel's Uint63 and Float64
//   modules (uint63.mbt, float64.mbt), whose results coincide with the C
//   macros on every input (division by zero, shifts >= 63, min_int / -1,
//   addmuldiv with p >= 63, frexp of non-normal floats, ...).

// The stack (rocq_memory.c) ---------------------------------------------------

///|
/// Rocq_stack_size / sizeof(value)
const VM_STACK_SIZE : Int = 4096

///|
/// Rocq_stack_threshold / sizeof(value)
pub const VM_STACK_THRESHOLD : Int = 256

///|
priv struct VmStack {
  mut data : FixedArray[Value]
  /// rocq_sp
  mut sp : Int
}

///|
let vm_stack : VmStack = {
  data: FixedArray::make(VM_STACK_SIZE, crazy_val),
  sp: VM_STACK_SIZE,
}

///|
/// realloc_rocq_stack: [required_space] is a size in words. The stack
/// pointer [vm_stack.sp] must be up to date.
fn realloc_vm_stack(required_space : Int) -> Unit {
  let old = vm_stack.data
  let high = old.length()
  let mut size = high
  while true {
    size *= 2
    if size >= high - vm_stack.sp + required_space {
      break
    }
  }
  let nd = FixedArray::make(size, crazy_val)
  let used = high - vm_stack.sp
  FixedArray::unsafe_blit(nd, size - used, old, vm_stack.sp, used)
  vm_stack.data = nd
  vm_stack.sp = size - used
}

///|
/// CHECK_STACK outside the interpreter.
fn vm_check_stack(num_args : Int) -> Unit {
  if vm_stack.sp - num_args < VM_STACK_THRESHOLD {
    realloc_vm_stack(num_args + VM_STACK_THRESHOLD)
  }
}

///|
/// Reset the stack (after an exception escaped the interpreter).
fn vm_reset_stack() -> Unit {
  vm_stack.sp = vm_stack.data.length()
}

///|
/// rocq_push_ra
pub fn vm_push_ra(tcode : Int) -> Unit {
  vm_check_stack(3)
  let sp = vm_stack.sp - 3
  let st = vm_stack.data
  st[sp] = VInt(tcode.to_int64())
  st[sp + 1] = val_int(0)
  st[sp + 2] = val_int(0)
  vm_stack.sp = sp
}

///|
/// rocq_push_val
pub fn vm_push_val(v : Value) -> Unit {
  vm_check_stack(1)
  vm_stack.sp -= 1
  vm_stack.data[vm_stack.sp] = v
}

///|
/// rocq_push_arguments
pub fn vm_push_arguments(args : Value) -> Unit {
  let nargs = wosize_val(args) - 3
  vm_check_stack(nargs)
  vm_stack.sp -= nargs
  let st = vm_stack.data
  let sp = vm_stack.sp
  for i in 0..<nargs {
    st[sp + i] = vm_field(args, i + 3)
  }
}

///|
/// rocq_push_vstack
pub fn vm_push_vstack(stk : FixedArray[Value], max_stack_size : Int) -> Unit {
  let len = stk.length()
  vm_check_stack(len)
  vm_stack.sp -= len
  let st = vm_stack.data
  let sp = vm_stack.sp
  for i in 0..<len {
    st[sp + i] = stk[i]
  }
  vm_check_stack(max_stack_size)
}

// Helpers ------------------------------------------------------------------------

///|
/// [Field(env, i)] for an environment (a closure or a fixpoint pointer).
fn env_field(env : Value, i : Int) -> Value {
  match env {
    VClos(c) => c.env[i - 2]
    _ => vm_field(env, i)
  }
}

///|
/// [env - n * 3 * sizeof(value)]: OFFSETCLOSURE.
fn offset_closure(env : Value, n : Int) -> Value {
  match env {
    VFix(b, i) => VFix(b, i - n)
    _ =>
      if n == 0 {
        env
      } else {
        abort("Rocq VM: OFFSETCLOSURE on a non-fixpoint environment")
      }
  }
}

///|
fn val_uint(v : Value) -> Int64 {
  match v {
    VInt(n) => n
    _ => abort("Rocq VM: not an integer")
  }
}

///|
fn val_double(v : Value) -> Double {
  match v {
    VFloat(f) => f
    _ => abort("Rocq VM: not a float")
  }
}

///|
fn ra_val(v : Value) -> Int {
  match v {
    VInt(n) => n.to_int()
    _ => abort("Rocq VM: not a return address")
  }
}

///|
fn is_double(v : Value) -> Bool {
  v is VFloat(_)
}

///|
fn is_uint63(v : Value) -> Bool {
  v is VInt(_)
}

///|
/// rocq_true / rocq_false
fn vm_bool(b : Bool) -> Value {
  if b {
    val_int(0)
  } else {
    val_int(1)
  }
}

///|
/// AllocCarry(c) with field 0 [v]
fn vm_carry(c : Bool, v : Int64) -> Value {
  VBlock(if c { 2 } else { 1 }, [val_long(v)])
}

///|
/// AllocPair()
fn vm_pair(a : Value, b : Value) -> Value {
  VBlock(1, [a, b])
}

///|
fn vm_parray(v : Value) -> Parray[Value] {
  match v {
    VArray(t) => t
    _ => abort("Rocq VM: not a primitive array")
  }
}

///|
/// The primitive array of a block built by [Genlambda.unsafe_mkPArray]
/// ([0_[0_[0_[elements] | default]]], the layout of an OCaml [Parray.t]).
fn parray_of_block(v : Value) -> Parray[Value] {
  match v {
    VBlock(0, [VBlock(0, [ar, def])]) => {
      let elems = match ar {
        VBlock(0, f) => Array::makei(f.length(), i => f[i])
        VInt(_) => []
        _ => abort("Rocq VM: ill-formed primitive array literal")
      }
      Parray::of_array(elems, def)
    }
    _ => abort("Rocq VM: not a primitive array")
  }
}

///|
fn vm_pstring(v : Value) -> Bytes {
  match v {
    VString(s) => s
    _ => abort("Rocq VM: not a primitive string")
  }
}

///|
/// The OCaml primitives of Vmsymtable.eval_caml_prim, by index.
fn vm_caml_call(k : Int, a1 : Value, a2 : Value, a3 : Value) -> Value {
  match k {
    0 => VArray(Parray::make(val_uint(a1), a2))
    1 => vm_parray(a1).get(val_uint(a2))
    2 => vm_parray(a1).default()
    3 => VArray(vm_parray(a1).set(val_uint(a2), a3))
    4 =>
      match a1 {
        VArray(t) => VArray(t.copy())
        _ => VArray(parray_of_block(a1))
      }
    5 => val_long(vm_parray(a1).length())
    6 => VString(pstring_make(val_uint(a1), val_uint(a2)))
    7 => val_long(pstring_length(vm_pstring(a1)))
    8 => val_long(pstring_get(vm_pstring(a1), val_uint(a2)))
    9 => VString(pstring_sub(vm_pstring(a1), val_uint(a2), val_uint(a3)))
    10 => VString(pstring_cat(vm_pstring(a1), vm_pstring(a2)))
    11 => {
      let c = pstring_compare(vm_pstring(a1), vm_pstring(a2))
      val_int(if c == 0 { 0 } else if c < 0 { 1 } else { 2 })
    }
    _ => abort("Rocq VM: unknown OCaml primitive")
  }
}

///|
fn caml_prim_index(v : Value) -> Int {
  match v {
    VInt(k) => k.to_int()
    _ => abort("Rocq VM: not an OCaml primitive")
  }
}

///|
fn float_class_value(x : Double) -> Value {
  let k = match float64_classify(x) {
    PNormal => 0
    NNormal => 1
    PSubn => 2
    NSubn => 3
    PZero => 4
    NZero => 5
    PInf => 6
    NInf => 7
    NaN => 8
  }
  val_int(k)
}

///|
/// The atom table and the global data of the current interpretation.
priv struct VmTables {
  mut atom_tbl : FixedArray[Value]
  mut global : Array[Value]
}

///|
let vm_tables : VmTables = { atom_tbl: [], global: [] }

// The interpreter ------------------------------------------------------------------

///|
/// rocq_interprete_ml: run the code at [pc] with the given registers; the
/// result is the accumulator at STOP.
pub fn vm_interprete(
  pc : Int,
  accu : Value,
  atom_tbl : FixedArray[Value],
  global : Array[Value],
  env : Value,
  extra_args : Int,
) -> Value raise @lib.Break {
  let saved_atom = vm_tables.atom_tbl
  let saved_global = vm_tables.global
  vm_tables.atom_tbl = atom_tbl
  vm_tables.global = global
  defer {
    vm_tables.atom_tbl = saved_atom
    vm_tables.global = saved_global
  }
  vm_interprete_loop(pc, accu, env, extra_args) catch {
    Break => {
      vm_reset_stack()
      raise Break
    }
  }
}

///|
fn vm_interprete_loop(
  pc0 : Int,
  accu0 : Value,
  env0 : Value,
  extra_args0 : Int,
) -> Value raise @lib.Break {
  let code = vm_code()
  let atom_tbl = vm_tables.atom_tbl
  let global = vm_tables.global
  let mut stack = vm_stack.data
  let mut sp = vm_stack.sp
  let mut pc = pc0
  let mut accu = accu0
  let mut env = env0
  let mut extra_args = extra_args0
  // CHECK_STACK(0)
  if sp < VM_STACK_THRESHOLD {
    vm_stack.sp = sp
    realloc_vm_stack(VM_STACK_THRESHOLD)
    stack = vm_stack.data
    sp = vm_stack.sp
  }
  // [op] is the instruction to execute; a [goto] to a label is a
  // re-dispatch with [next] set to that label's instruction.
  let mut next = -1
  let mut prim_fail = 0
  while true {
    let op = if next >= 0 {
      let o = next
      next = -1
      o
    } else {
      let o = code[pc]
      pc += 1
      o
    }
    match op {
      // Basic stack operations
      OP_ACC0 => accu = stack[sp]
      OP_ACC1 => accu = stack[sp + 1]
      OP_ACC2 => accu = stack[sp + 2]
      OP_ACC3 => accu = stack[sp + 3]
      OP_ACC4 => accu = stack[sp + 4]
      OP_ACC5 => accu = stack[sp + 5]
      OP_ACC6 => accu = stack[sp + 6]
      OP_ACC7 => accu = stack[sp + 7]
      OP_ACC => {
        accu = stack[sp + code[pc]]
        pc += 1
      }
      OP_PUSH => {
        sp -= 1
        stack[sp] = accu
      }
      OP_PUSHACC1
      | OP_PUSHACC2
      | OP_PUSHACC3
      | OP_PUSHACC4
      | OP_PUSHACC5
      | OP_PUSHACC6
      | OP_PUSHACC7 => {
        sp -= 1
        stack[sp] = accu
        accu = stack[sp + (op - OP_PUSHACC1 + 1)]
      }
      OP_PUSHACC => {
        sp -= 1
        stack[sp] = accu
        accu = stack[sp + code[pc]]
        pc += 1
      }
      OP_PUSHACCMANY => {
        let first = code[pc]
        let size = code[pc + 1]
        pc += 2
        sp -= size
        stack[sp + size - 1] = accu
        for i = size - 1; i > 0; i = i - 1 {
          stack[sp + i - 1] = stack[sp + first + i]
        }
        accu = stack[sp + first]
      }
      OP_POP => {
        sp += code[pc]
        pc += 1
      }
      // Access in heap-allocated environment
      OP_ENVACC0 | OP_ENVACC1 | OP_ENVACC2 | OP_ENVACC3 =>
        accu = env_field(env, op - OP_ENVACC0 + 2)
      OP_ENVACC => {
        accu = env_field(env, 2 + code[pc])
        pc += 1
      }
      OP_PUSHENVACC0 | OP_PUSHENVACC1 | OP_PUSHENVACC2 | OP_PUSHENVACC3 => {
        sp -= 1
        stack[sp] = accu
        accu = env_field(env, op - OP_PUSHENVACC0 + 2)
      }
      OP_PUSHENVACC => {
        sp -= 1
        stack[sp] = accu
        accu = env_field(env, 2 + code[pc])
        pc += 1
      }
      OP_PUSHENVACCMANY => {
        let first = code[pc] + 2
        let size = code[pc + 1]
        pc += 2
        sp -= size
        for i in 1..<size {
          stack[sp + i - 1] = env_field(env, first + i)
        }
        stack[sp + size - 1] = accu
        accu = env_field(env, first)
      }
      // Function application
      OP_PUSH_RETADDR => {
        sp -= 3
        stack[sp] = VInt((pc + code[pc]).to_int64())
        stack[sp + 1] = env
        stack[sp + 2] = val_int(extra_args)
        extra_args = 0
        pc += 1
      }
      OP_APPLY => {
        extra_args = code[pc] - 1
        pc = code_val(accu)
        env = accu
        next = VM_CHECK_STACK
      }
      OP_APPLY1 | OP_APPLY2 | OP_APPLY3 | OP_APPLY4 => {
        let n = op - OP_APPLY1 + 1
        for i in 0..<n {
          stack[sp - 3 + i] = stack[sp + i]
        }
        sp -= 3
        stack[sp + n] = VInt(pc.to_int64())
        stack[sp + n + 1] = env
        stack[sp + n + 2] = val_int(extra_args)
        pc = code_val(accu)
        env = accu
        extra_args = n - 1
        next = VM_CHECK_STACK
      }
      VM_CHECK_STACK => {
        // check_stack
        if sp < VM_STACK_THRESHOLD {
          vm_stack.sp = sp
          realloc_vm_stack(VM_STACK_THRESHOLD)
          stack = vm_stack.data
          sp = vm_stack.sp
        }
        vm_stack.sp = sp
        @lib.Control::check_for_interrupt()
      }
      OP_ENSURESTACKCAPACITY => {
        let size = code[pc]
        pc += 1
        if sp - size < VM_STACK_THRESHOLD {
          vm_stack.sp = sp
          realloc_vm_stack(size + VM_STACK_THRESHOLD)
          stack = vm_stack.data
          sp = vm_stack.sp
        }
      }
      OP_APPTERM => {
        let nargs = code[pc]
        let slotsize = code[pc + 1]
        pc += 1
        let newsp = sp + slotsize - nargs
        for i = nargs - 1; i >= 0; i = i - 1 {
          stack[newsp + i] = stack[sp + i]
        }
        sp = newsp
        pc = code_val(accu)
        env = accu
        extra_args += nargs - 1
        next = VM_CHECK_STACK
      }
      OP_APPTERM1 | OP_APPTERM2 | OP_APPTERM3 => {
        let n = op - OP_APPTERM1 + 1
        let newsp = sp + code[pc] - n
        for i = n - 1; i >= 0; i = i - 1 {
          stack[newsp + i] = stack[sp + i]
        }
        sp = newsp
        pc = code_val(accu)
        env = accu
        extra_args += n - 1
        next = VM_CHECK_STACK
      }
      OP_RETURN => {
        sp += code[pc]
        pc += 1
        if extra_args > 0 {
          extra_args -= 1
          pc = code_val(accu)
          env = accu
        } else {
          pc = ra_val(stack[sp])
          env = stack[sp + 1]
          extra_args = ra_val(stack[sp + 2])
          sp += 3
        }
      }
      OP_RESTART => {
        let num_args = wosize_val(env) - 3
        if sp - num_args < VM_STACK_THRESHOLD {
          vm_stack.sp = sp
          realloc_vm_stack(num_args + VM_STACK_THRESHOLD)
          stack = vm_stack.data
          sp = vm_stack.sp
        }
        sp -= num_args
        for i in 0..<num_args {
          stack[sp + i] = vm_field(env, i + 3)
        }
        env = vm_field(env, 2)
        extra_args += num_args
      }
      OP_GRAB => {
        let required = code[pc]
        pc += 1
        if extra_args >= required {
          extra_args -= required
        } else {
          let num_args = 1 + extra_args
          let f = FixedArray::make(num_args + 1, env)
          for i in 0..<num_args {
            f[i + 1] = stack[sp + i]
          }
          accu = VClos({ code: pc - 3, env: f })
          sp += num_args
          pc = ra_val(stack[sp])
          env = stack[sp + 1]
          extra_args = ra_val(stack[sp + 2])
          sp += 3
        }
      }
      OP_GRABREC => {
        let rec_pos = code[pc]
        pc += 1
        if rec_pos <= extra_args && !is_accu(stack[sp + rec_pos]) {
          pc += 1
          env = match env {
            VFix(b, _) => VFix(b, b.codes.length() - 1)
            _ => abort("Rocq VM: GRABREC on a non-fixpoint")
          }
        } else if extra_args < rec_pos {
          // Partial application
          let num_args = 1 + extra_args
          let f = FixedArray::make(num_args + 1, env)
          for i in 0..<num_args {
            f[i + 1] = stack[sp + i]
          }
          accu = VClos({ code: pc - 3, env: f })
          sp += num_args
          pc = ra_val(stack[sp])
          env = stack[sp + 1]
          extra_args = ra_val(stack[sp + 2])
          sp += 3
        } else {
          // The recursive argument is an accumulator
          let f = FixedArray::make(rec_pos + 1, env)
          for i in 0..<rec_pos {
            f[i + 1] = stack[sp + i]
          }
          sp += rec_pos
          let partial = VClos({ code: pc, env: f })
          let block = VBlock(FIX_APP_TAG, [stack[sp], partial])
          sp += 1
          let num_args = extra_args - rec_pos
          let g = FixedArray::make(num_args + 1, block)
          for i in 0..<num_args {
            g[i + 1] = stack[sp + i]
          }
          sp += num_args
          accu = VClos({ code: accumulate, env: g })
          pc = ra_val(stack[sp])
          env = stack[sp + 1]
          extra_args = ra_val(stack[sp + 2])
          sp += 3
        }
      }
      OP_CLOSURE => {
        let nvars = code[pc]
        pc += 1
        if nvars > 0 {
          sp -= 1
          stack[sp] = accu
        }
        let f = FixedArray::make(nvars, crazy_val)
        for i in 0..<nvars {
          f[i] = stack[sp + i]
        }
        accu = VClos({ code: pc + code[pc], env: f })
        pc += 1
        sp += nvars
      }
      OP_CLOSUREREC => {
        let nfuncs = code[pc]
        let nvars = code[pc + 1]
        let start = code[pc + 2]
        pc += 3
        if nvars > 0 {
          sp -= 1
          stack[sp] = accu
        }
        let types = FixedArray::makei(nfuncs, i => pc + code[pc + i])
        pc += nfuncs
        let codes = FixedArray::makei(nfuncs, i => pc + code[pc + i])
        let fvs = FixedArray::makei(nvars, i => stack[sp + i])
        sp += nvars
        pc += nfuncs
        accu = VFix({ codes, fvs, types }, start)
      }
      OP_CLOSURECOFIX => {
        let nfunc = code[pc]
        let nvars = code[pc + 1]
        let start = code[pc + 2]
        pc += 3
        if nvars > 0 {
          sp -= 1
          stack[sp] = accu
        }
        let types = FixedArray::makei(nfunc, i => pc + code[pc + i])
        pc += nfunc
        sp -= 1
        stack[sp] = VCodes(types)
        // Creation of the accumulate blocks
        for _ in 0..<nfunc {
          sp -= 1
          stack[sp] = VClos({ code: accumulate, env: [val_int(1)] })
        }
        // Creation of the cofix functions
        let p = sp
        let size = nfunc + nvars + 3
        for i in 0..<nfunc {
          let f = FixedArray::make(size - 2, crazy_val)
          for j in 0..<nfunc {
            f[j] = stack[p + j]
          }
          f[size - 3] = stack[p + nfunc]
          for j = nfunc + 1; j <= nfunc + nvars; j = j + 1 {
            f[j - 1] = stack[p + j]
          }
          let clos = VClos({ code: pc + code[pc + i], env: f })
          let block = VBlock(COFIX_TAG, [clos])
          vm_set_field(stack[p + i], 2, block)
        }
        pc += nfunc
        accu = stack[p + start]
        sp = p + nfunc + 1 + nvars
      }
      OP_OFFSETCLOSURE0 => accu = env
      OP_OFFSETCLOSURE1 => accu = offset_closure(env, 1)
      OP_OFFSETCLOSURE => {
        accu = offset_closure(env, code[pc])
        pc += 1
      }
      OP_PUSHOFFSETCLOSURE0 => {
        sp -= 1
        stack[sp] = accu
        accu = env
      }
      OP_PUSHOFFSETCLOSURE1 => {
        sp -= 1
        stack[sp] = accu
        accu = offset_closure(env, 1)
      }
      OP_PUSHOFFSETCLOSURE => {
        sp -= 1
        stack[sp] = accu
        accu = offset_closure(env, code[pc])
        pc += 1
      }
      // Access to global variables
      OP_GETGLOBAL => {
        accu = global[code[pc]]
        pc += 1
      }
      OP_PUSHGETGLOBAL => {
        sp -= 1
        stack[sp] = accu
        accu = global[code[pc]]
        pc += 1
      }
      // Allocation of blocks
      OP_MAKEBLOCK => {
        let wosize = code[pc]
        let tag = code[pc + 1]
        pc += 2
        if wosize == 0 {
          accu = VBlock(tag, [])
        } else {
          let f = FixedArray::make(wosize, accu)
          for i in 1..<wosize {
            f[i] = stack[sp]
            sp += 1
          }
          accu = VBlock(tag, f)
        }
      }
      OP_MAKEBLOCK1 => {
        let tag = code[pc]
        pc += 1
        accu = VBlock(tag, [accu])
      }
      OP_MAKEBLOCK2 => {
        let tag = code[pc]
        pc += 1
        accu = VBlock(tag, [accu, stack[sp]])
        sp += 1
      }
      OP_MAKEBLOCK3 => {
        let tag = code[pc]
        pc += 1
        accu = VBlock(tag, [accu, stack[sp], stack[sp + 1]])
        sp += 2
      }
      OP_MAKEBLOCK4 => {
        let tag = code[pc]
        pc += 1
        accu = VBlock(tag, [accu, stack[sp], stack[sp + 1], stack[sp + 2]])
        sp += 3
      }
      // Access to components of blocks
      OP_SWITCH => {
        let sizes = code[pc]
        pc += 1
        match accu {
          VInt(n) => pc += code[pc + n.to_int()]
          _ => {
            let mut index = tag_val(accu)
            if index == CLOSURE_TAG {
              index = 0
            }
            // [sizes] is an unsigned 32-bit word upstream
            pc += code[pc + ((sizes >> 8) & 0xFFFFFF) + index]
          }
        }
      }
      OP_PUSHFIELDS => {
        let size = code[pc]
        pc += 1
        sp -= size
        for i in 0..<size {
          stack[sp + i] = vm_field(accu, i)
        }
      }
      OP_GETFIELD0 => accu = vm_field(accu, 0)
      OP_GETFIELD1 => accu = vm_field(accu, 1)
      OP_GETFIELD => {
        accu = vm_field(accu, code[pc])
        pc += 1
      }
      OP_SETFIELD => {
        vm_set_field(accu, code[pc], stack[sp])
        sp += 1
        pc += 1
      }
      OP_PROJ => {
        if is_accu(accu) {
          sp -= 1
          stack[sp] = accu
          accu = vm_field(accu, 2)
          let t = tag_val(accu)
          if t == COFIX_TAG {
            // We are forcing a cofix
            sp -= 2
            stack[sp] = VInt((pc - 1).to_int64())
            stack[sp + 1] = env
            env = vm_field(accu, 0)
            accu = stack[sp + 2]
            stack[sp + 2] = val_int(extra_args)
            let nargs = wosize_val(accu) - 3
            if sp - (nargs + 1) < VM_STACK_THRESHOLD {
              vm_stack.sp = sp
              realloc_vm_stack(nargs + 1 + VM_STACK_THRESHOLD)
              stack = vm_stack.data
              sp = vm_stack.sp
            }
            sp -= nargs
            for i in 0..<nargs {
              stack[sp + i] = vm_field(accu, i + 3)
            }
            sp -= 1
            stack[sp] = accu
            extra_args = nargs
            pc = code_val(env)
            next = VM_CHECK_STACK
          } else if t == COFIX_EVALUATED_TAG {
            accu = vm_field(accu, 1)
            sp += 1
            next = OP_PROJ // goto do_proj
          } else {
            let index = code[pc]
            pc += 1
            let atom = VBlock(PROJ_TAG, [val_int(index), stack[sp]])
            sp += 1
            accu = VClos({ code: accumulate, env: [atom] })
          }
        } else {
          accu = vm_field(accu, code[pc])
          pc += 1
        }
      }
      // Integer constants
      OP_CONST0 | OP_CONST1 | OP_CONST2 | OP_CONST3 =>
        accu = val_int(op - OP_CONST0)
      OP_CONSTINT => {
        accu = val_int(code[pc])
        pc += 1
      }
      OP_PUSHCONST0 | OP_PUSHCONST1 | OP_PUSHCONST2 | OP_PUSHCONST3 => {
        sp -= 1
        stack[sp] = accu
        accu = val_int(op - OP_PUSHCONST0)
      }
      OP_PUSHCONSTINT => {
        sp -= 1
        stack[sp] = accu
        accu = val_int(code[pc])
        pc += 1
      }
      // Special operations for reduction of open term
      OP_ACCUMULATE => {
        let c = match env {
          VClos(c) => c
          _ => abort("Rocq VM: ACCUMULATE on a non-accumulator")
        }
        let size = c.env.length()
        let n = extra_args + 1
        let f = FixedArray::make(size + n, crazy_val)
        for i in 0..<size {
          f[i] = c.env[i]
        }
        for i in 0..<n {
          f[size + i] = stack[sp + i]
        }
        sp += n
        accu = VClos({ code: c.code, env: f })
        pc = ra_val(stack[sp])
        env = stack[sp + 1]
        extra_args = ra_val(stack[sp + 2])
        sp += 3
      }
      OP_MAKESWITCHBLOCK => {
        sp -= 1
        stack[sp] = accu
        accu = vm_field(accu, 2)
        let t = tag_val(accu)
        if t == COFIX_TAG {
          // We are forcing a cofix
          sp -= 2
          pc += 1
          stack[sp] = VInt((pc + code[pc]).to_int64())
          stack[sp + 1] = env
          env = vm_field(accu, 0)
          accu = stack[sp + 2]
          stack[sp + 2] = val_int(extra_args)
          let nargs = wosize_val(accu) - 3
          if sp - (nargs + 1) < VM_STACK_THRESHOLD {
            vm_stack.sp = sp
            realloc_vm_stack(nargs + 1 + VM_STACK_THRESHOLD)
            stack = vm_stack.data
            sp = vm_stack.sp
          }
          sp -= nargs
          for i in 0..<nargs {
            stack[sp + i] = vm_field(accu, i + 3)
          }
          sp -= 1
          stack[sp] = accu
          extra_args = nargs
          pc = code_val(env)
          next = VM_CHECK_STACK
        } else if t == COFIX_EVALUATED_TAG {
          accu = vm_field(accu, 1)
          pc += 1
          pc = pc + code[pc]
          sp += 1
        } else {
          let typlbl = pc + code[pc]
          pc += 1
          let swlbl = pc + code[pc]
          pc += 1
          let annot_v = global[code[pc]]
          pc += 1
          let sz = code[pc]
          pc += 1
          let annot = match annot_v {
            VAnnot(a) => a
            _ => abort("Rocq VM: MAKESWITCHBLOCK without annotation")
          }
          // We save the stack (sp[0] would be the annotation)
          let ofs = if annot.tailcall { 1 } else { 4 }
          let stk = FixedArray::makei(sz, i => stack[sp + i + ofs])
          let sw : VSwitchRec = {
            sw_type_code: typlbl,
            sw_code: swlbl,
            sw_annot: annot,
            sw_stk: stk,
            sw_env: env,
          }
          let atom = VBlock(SWITCH_TAG, [stack[sp], VSwitch(sw)])
          sp += 1
          accu = VClos({ code: accumulate, env: [atom] })
        }
      }
      OP_MAKEACCU => {
        let n = extra_args + 1
        let f = FixedArray::make(n + 1, atom_tbl[code[pc]])
        for i in 0..<n {
          f[i + 1] = stack[sp + i]
        }
        sp += n
        accu = VClos({ code: accumulate, env: f })
        pc = ra_val(stack[sp])
        env = stack[sp + 1]
        extra_args = ra_val(stack[sp + 2])
        sp += 3
      }
      OP_SUBSTINSTANCE => {
        accu = VInst(
          subst_instance_instance(
            uni_instance(accu),
            uni_instance(global[code[pc]]),
          ),
        )
        pc += 1
      }
      OP_BRANCH => pc += code[pc]
      // Primitive integers
      OP_CHECKADDINT63 => {
        if is_uint63(accu) && is_uint63(stack[sp]) {
          pc += 1
          accu = val_long(uint63_add(val_uint(accu), val_uint(stack[sp])))
          sp += 1
        } else {
          prim_fail = 2
        }
      }
      OP_CHECKADDCINT63 | OP_CHECKADDCARRYCINT63 => {
        if is_uint63(accu) && is_uint63(stack[sp]) {
          pc += 1
          let x = val_uint(accu)
          let y = val_uint(stack[sp])
          if op == OP_CHECKADDCINT63 {
            let r = uint63_add(x, y)
            accu = vm_carry(uint63_lt(r, y), r)
          } else {
            let r = uint63_add(uint63_add(x, y), 1L)
            accu = vm_carry(uint63_le(r, y), r)
          }
          sp += 1
        } else {
          prim_fail = 2
        }
      }
      OP_CHECKSUBINT63 => {
        if is_uint63(accu) && is_uint63(stack[sp]) {
          pc += 1
          accu = val_long(uint63_sub(val_uint(accu), val_uint(stack[sp])))
          sp += 1
        } else {
          prim_fail = 2
        }
      }
      OP_CHECKSUBCINT63 | OP_CHECKSUBCARRYCINT63 => {
        if is_uint63(accu) && is_uint63(stack[sp]) {
          pc += 1
          let x = val_uint(accu)
          let y = val_uint(stack[sp])
          if op == OP_CHECKSUBCINT63 {
            accu = vm_carry(uint63_lt(x, y), uint63_sub(x, y))
          } else {
            accu = vm_carry(uint63_le(x, y), uint63_sub(uint63_sub(x, y), 1L))
          }
          sp += 1
        } else {
          prim_fail = 2
        }
      }
      OP_CHECKMULINT63 => {
        if is_uint63(accu) && is_uint63(stack[sp]) {
          pc += 1
          accu = val_long(uint63_mul(val_uint(accu), val_uint(stack[sp])))
          sp += 1
        } else {
          prim_fail = 2
        }
      }
            OP_CHECKMULCINT63 =>
              if is_uint63(accu) && is_uint63(stack[sp]) {
                pc += 1
                let (h, l) = uint63_mulc(val_uint(accu), val_uint(stack[sp]))
                accu = vm_pair(val_long(h), val_long(l))
                sp += 1
              } else {
                prim_fail = 2
              }
            OP_CHECKDIVINT63 =>
              if is_uint63(accu) && is_uint63(stack[sp]) {
                pc += 1
                accu = val_long(uint63_div(val_uint(accu), val_uint(stack[sp])))
                sp += 1
              } else {
                prim_fail = 2
              }
            OP_CHECKMODINT63 =>
              if is_uint63(accu) && is_uint63(stack[sp]) {
                pc += 1
                accu = val_long(uint63_rem(val_uint(accu), val_uint(stack[sp])))
                sp += 1
              } else {
                prim_fail = 2
              }
            OP_CHECKDIVSINT63 =>
              if is_uint63(accu) && is_uint63(stack[sp]) {
                pc += 1
                accu = val_long(
                  uint63_divs(val_uint(accu), val_uint(stack[sp])),
                )
                sp += 1
              } else {
                prim_fail = 2
              }
            OP_CHECKMODSINT63 =>
              if is_uint63(accu) && is_uint63(stack[sp]) {
                pc += 1
                accu = val_long(
                  uint63_rems(val_uint(accu), val_uint(stack[sp])),
                )
                sp += 1
              } else {
                prim_fail = 2
              }
            OP_CHECKDIVEUCLINT63 =>
              if is_uint63(accu) && is_uint63(stack[sp]) {
                pc += 1
                let x = val_uint(accu)
                let y = val_uint(stack[sp])
                if y == 0L {
                  accu = vm_pair(stack[sp], accu)
                } else {
                  accu = vm_pair(
                    val_long(uint63_div(x, y)),
                    val_long(uint63_rem(x, y)),
                  )
                }
                sp += 1
              } else {
                prim_fail = 2
              }
            OP_CHECKDIV21INT63 =>
              if is_uint63(accu) &&
                is_uint63(stack[sp]) &&
                is_uint63(stack[sp + 1]) {
                pc += 1
                let (q, r) = uint63_div21(
                  val_uint(accu),
                  val_uint(stack[sp]),
                  val_uint(stack[sp + 1]),
                )
                accu = vm_pair(val_long(q), val_long(r))
                sp += 2
              } else {
                prim_fail = 3
              }
            OP_CHECKLXORINT63
            | OP_CHECKLORINT63
            | OP_CHECKLANDINT63
            | OP_CHECKLSLINT63
            | OP_CHECKLSRINT63
            | OP_CHECKASRINT63 =>
              if is_uint63(accu) && is_uint63(stack[sp]) {
                pc += 1
                let x = val_uint(accu)
                let y = val_uint(stack[sp])
                let r = match op {
                  OP_CHECKLXORINT63 => uint63_l_xor(x, y)
                  OP_CHECKLORINT63 => uint63_l_or(x, y)
                  OP_CHECKLANDINT63 => uint63_l_and(x, y)
                  OP_CHECKLSLINT63 => uint63_l_sl(x, y)
                  OP_CHECKLSRINT63 => uint63_l_sr(x, y)
                  _ => uint63_a_sr(x, y)
                }
                accu = val_long(r)
                sp += 1
              } else {
                prim_fail = 2
              }
            OP_CHECKADDMULDIVINT63 =>
              if is_uint63(accu) &&
                is_uint63(stack[sp]) &&
                is_uint63(stack[sp + 1]) {
                pc += 1
                accu = val_long(
                  uint63_addmuldiv(
                    val_uint(accu),
                    val_uint(stack[sp]),
                    val_uint(stack[sp + 1]),
                  ),
                )
                sp += 2
              } else {
                prim_fail = 3
              }
            OP_CHECKEQINT63
            | OP_CHECKLTINT63
            | OP_CHECKLEINT63
            | OP_CHECKLTSINT63
            | OP_CHECKLESINT63 =>
              if is_uint63(accu) && is_uint63(stack[sp]) {
                pc += 1
                let x = val_uint(accu)
                let y = val_uint(stack[sp])
                let b = match op {
                  OP_CHECKEQINT63 => x == y
                  OP_CHECKLTINT63 => uint63_lt(x, y)
                  OP_CHECKLEINT63 => uint63_le(x, y)
                  OP_CHECKLTSINT63 => uint63_lts(x, y)
                  _ => uint63_les(x, y)
                }
                accu = vm_bool(b)
                sp += 1
              } else {
                prim_fail = 2
              }
            OP_CHECKCOMPAREINT63 | OP_CHECKCOMPARESINT63 =>
              if is_uint63(accu) && is_uint63(stack[sp]) {
                pc += 1
                let x = val_uint(accu)
                let y = val_uint(stack[sp])
                if x == y {
                  accu = val_int(0)
                } else {
                  let b = if op == OP_CHECKCOMPAREINT63 {
                    uint63_lt(x, y)
                  } else {
                    uint63_lts(x, y)
                  }
                  accu = val_int(if b { 1 } else { 2 })
                }
                sp += 1
              } else {
                prim_fail = 2
              }
            OP_CHECKHEAD0INT63 | OP_CHECKTAIL0INT63 =>
              if is_uint63(accu) {
                pc += 1
                let x = val_uint(accu)
                accu = val_long(
                  if op == OP_CHECKHEAD0INT63 {
                    uint63_head0(x)
                  } else {
                    uint63_tail0(x)
                  },
                )
              } else {
                prim_fail = 1
              }
            // Primitive floats
            OP_CHECKOPPFLOAT
            | OP_CHECKABSFLOAT
            | OP_CHECKSQRTFLOAT
            | OP_CHECKNEXTUPFLOAT
            | OP_CHECKNEXTDOWNFLOAT
            | OP_CHECKNEXTUPFLOATINPLACE
            | OP_CHECKNEXTDOWNFLOATINPLACE =>
              if is_double(accu) {
                pc += 1
                let x = val_double(accu)
                let r = match op {
                  OP_CHECKOPPFLOAT => float64_opp(x)
                  OP_CHECKABSFLOAT => float64_abs(x)
                  OP_CHECKSQRTFLOAT => float64_sqrt(x)
                  OP_CHECKNEXTUPFLOAT | OP_CHECKNEXTUPFLOATINPLACE =>
                    float64_next_up(x)
                  _ => float64_next_down(x)
                }
                accu = VFloat(r)
              } else {
                prim_fail = 1
              }
            OP_CHECKEQFLOAT
            | OP_CHECKLTFLOAT
            | OP_CHECKLEFLOAT
            | OP_CHECKEQUALFLOAT =>
              if is_double(accu) && is_double(stack[sp]) {
                pc += 1
                let x = val_double(accu)
                let y = val_double(stack[sp])
                let b = match op {
                  OP_CHECKEQFLOAT => x == y
                  OP_CHECKLTFLOAT => x < y
                  OP_CHECKLEFLOAT => x <= y
                  _ =>
                    if x == y {
                      x != 0.0 || float64_sign(x) == float64_sign(y)
                    } else {
                      x != x && y != y
                    }
                }
                accu = vm_bool(b)
                sp += 1
              } else {
                prim_fail = 2
              }
            OP_CHECKCOMPAREFLOAT =>
              if is_double(accu) && is_double(stack[sp]) {
                pc += 1
                let x = val_double(accu)
                let y = val_double(stack[sp])
                sp += 1
                accu = if x < y {
                  val_int(1)
                } else if x > y {
                  val_int(2)
                } else if x == y {
                  val_int(0)
                } else {
                  val_int(3)
                }
              } else {
                prim_fail = 2
              }
            OP_CHECKCLASSIFYFLOAT =>
              if is_double(accu) {
                pc += 1
                accu = float_class_value(val_double(accu))
              } else {
                prim_fail = 1
              }
            OP_CHECKADDFLOAT
            | OP_CHECKSUBFLOAT
            | OP_CHECKMULFLOAT
            | OP_CHECKDIVFLOAT =>
              if is_double(accu) && is_double(stack[sp]) {
                pc += 1
                let x = val_double(accu)
                let y = val_double(stack[sp])
                sp += 1
                accu = VFloat(
                  match op {
                    OP_CHECKADDFLOAT => float64_add(x, y)
                    OP_CHECKSUBFLOAT => float64_sub(x, y)
                    OP_CHECKMULFLOAT => float64_mul(x, y)
                    _ => float64_div(x, y)
                  },
                )
              } else {
                prim_fail = 2
              }
            OP_CHECKFLOATOFINT63 =>
              if is_uint63(accu) {
                pc += 1
                accu = VFloat(float64_of_uint63(val_uint(accu)))
              } else {
                prim_fail = 1
              }
            OP_CHECKFLOATNORMFRMANTISSA =>
              if is_double(accu) {
                pc += 1
                accu = val_long(float64_normfr_mantissa(val_double(accu)))
              } else {
                prim_fail = 1
              }
            OP_CHECKFRSHIFTEXP =>
              if is_double(accu) {
                pc += 1
                let (m, e) = float64_frshiftexp(val_double(accu))
                accu = vm_pair(VFloat(m), val_long(e))
              } else {
                prim_fail = 1
              }
            OP_CHECKLDSHIFTEXP =>
              if is_double(accu) && is_uint63(stack[sp]) {
                pc += 1
                accu = VFloat(
                  float64_ldshiftexp(val_double(accu), val_uint(stack[sp])),
                )
                sp += 1
              } else {
                prim_fail = 2
              }
            // OCaml primitives
            OP_CHECKCAMLCALL2_1 =>
              if !is_accu(accu) {
                pc += 1
                accu = vm_caml_call(
                  caml_prim_index(global[code[pc]]),
                  accu,
                  stack[sp],
                  crazy_val,
                )
                sp += 1
                pc += 1
              } else {
                pc += code[pc]
              }
            OP_CHECKCAMLCALL1 =>
              if !is_accu(accu) {
                pc += 1
                accu = vm_caml_call(
                  caml_prim_index(global[code[pc]]),
                  accu,
                  crazy_val,
                  crazy_val,
                )
                pc += 1
              } else {
                pc += code[pc]
              }
            OP_CHECKCAMLCALL2 =>
              if !is_accu(accu) && !is_accu(stack[sp]) {
                pc += 1
                accu = vm_caml_call(
                  caml_prim_index(global[code[pc]]),
                  accu,
                  stack[sp],
                  crazy_val,
                )
                sp += 1
                pc += 1
              } else {
                pc += code[pc]
              }
            OP_CHECKCAMLCALL3 | OP_CHECKCAMLCALL3_1 =>
              if !is_accu(accu) &&
                !is_accu(stack[sp]) &&
                (op == OP_CHECKCAMLCALL3_1 || !is_accu(stack[sp + 1])) {
                pc += 1
                accu = vm_caml_call(
                  caml_prim_index(global[code[pc]]),
                  accu,
                  stack[sp],
                  stack[sp + 1],
                )
                sp += 2
                pc += 1
              } else {
                pc += code[pc]
              }
            OP_STOP => {
              vm_stack.sp = sp
              return accu
            }
            _ => abort("Rocq VM: Fatal error: bad opcode")
    }
    if prim_fail > 0 {
      // CheckPrimArgs failed: apply the primitive's constant (goto
      // apply1/2/3); [prim_fail] is the number of arguments.
      let n = prim_fail
      prim_fail = 0
      sp -= 1
      stack[sp] = accu
      accu = global[code[pc]]
      pc += 1
      for i in 0..<n {
        stack[sp - 3 + i] = stack[sp + i]
      }
      sp -= 3
      stack[sp + n] = VInt(pc.to_int64())
      stack[sp + n + 1] = env
      stack[sp + n + 2] = val_int(extra_args)
      pc = code_val(accu)
      env = accu
      extra_args = n - 1
      next = VM_CHECK_STACK
    }
  }
  abort("unreachable")
}

///|
/// A pseudo-opcode for the [check_stack] label.
const VM_CHECK_STACK : Int = 1000

