// Port of kernel/vmvalues.ml and of the value helpers of
// kernel/byterun/rocq_values.c and rocq_fix_code.c: the values of the
// bytecode virtual machine.
//
// Upstream, VM values are OCaml heap blocks whose header tags and layout the
// C interpreter reads directly (Obj.magic everywhere). Here they are the
// MoonBit enum [Value]; each case stands for one kind of OCaml block, and
// the interpreter (vminterp.mbt) and the helpers below read them with the
// same field numbering as upstream:
//
// - [VInt(n)]: an OCaml immediate (Val_long): constant constructors (their
//   tag), unsigned 63-bit integers (as upstream on 64-bit platforms, where
//   they are immediates too), the dummy [crazy_val].
// - [VBlock(tag, fields)]: a structured block: a non-constant constructor
//   (tags 1..245, nested beyond as upstream), a product
//   [0_[vm_dom | vm_codom]], an atom block of an accumulator (tags
//   [proj_tag]..[cofix_evaluated_tag]).
// - [VClos(c)]: a block with [Closure_tag] that is not a fixpoint: a
//   function [Ct_[C | envofs=2 | fv1 ... fvn]], a partial application
//   [Ct_[RESTART::C | 2 | vf | arg1 ... argn]], an accumulator
//   [At_[accumulate | 2 | atom | arg1 ... argn]], a cofixpoint function.
//   [c.code] is field 0 (a code pointer); field 1 (envofs) is always 2 and
//   not stored; [c.env] holds the fields 2, 3, ...
// - [VFix(b, i)]: the pointer to the [i]-th function of a mutual fixpoint
//   block [Ct_[C1|envofs1|Infix_t|C2|envofs2|...|Cn|envofsn=2|fv1...fvn|types]]
//   (an infix pointer when [i > 0]). The block [b] keeps the code
//   pointers, the free variables and the type codes apart; [vm_field]
//   computes the upstream field numbering. The block holds no pointer to
//   itself, so fixpoints create no reference cycle.
// - [VAtom(a)]: an OCaml [atom] value (tags 0..2: [Aid], [Aind], [Asort]).
// - [VFloat], [VString], [VArray]: the boxed floats, strings and primitive
//   arrays of upstream (Double_tag, String_tag, [Parray.t]).
// - [VCodes(codes)]: an abstract block of code pointers (the type vectors of
//   fixpoints and cofixpoints).
// - [VSwitch(sw)], [VAnnot(a)], [VInst(u)]: the OCaml records [vswitch]
//   and [annot_switch] and universe instances, which the interpreter stores
//   as opaque values.
//
// Code pointers ([tcode]) are indices into one growable array of 32-bit
// words, the code arena ([vm_code]): the bytecode of every patched code
// (rocq_tcode_of_code), the [accumulate] code, the [MAKEACCU] codes of
// [relaccu_tbl] and the [POP n; STOP] codes of [popstop_tbl]. As upstream
// (which never frees C-allocated bytecode), code is never freed.
//
// Deviations:
// - Upstream's [Values.kind] has a [Vint64] case for 32-bit platforms
//   (uint63 as custom blocks); as on 64-bit platforms, unsigned integers are
//   immediates here and [vm_whd_val] returns [Vconst] for them.
// - The cofixpoint accumulators of upstream form reference cycles (a
//   forced cofixpoint without arguments points to its own result); under
//   the reference counting of the native backend such values are not freed.
// - [id_key] is [IdKey] with constructors [IdConstKey], [IdVarKey],
//   [IdRelKey], [IdEvarKey]; zippers are [VZapp], [VZfix], [VZswitch],
//   [VZproj] (the upstream names are taken by CClosure in this package).
// - [arguments], [vfun], [vfix], [vcofix], [vprod], [vblock], [vm_env],
//   [to_update] are all [Value] (their accessors abort on another case, as
//   the upstream [Obj.magic] casts would misbehave).

///|
/// Vmvalues.tag
pub type VmTag = Int32

///|
pub const TYPE_ATOM_TAG : Int32 = 2

///|
pub const MAX_ATOM_TAG : Int32 = 2

///|
pub const PROJ_TAG : Int32 = 3

///|
pub const FIX_APP_TAG : Int32 = 4

///|
pub const SWITCH_TAG : Int32 = 5

///|
pub const COFIX_TAG : Int32 = 6

///|
pub const COFIX_EVALUATED_TAG : Int32 = 7

///|
/// Obj.last_non_constant_constructor_tag
pub const LAST_NON_CONSTANT_CONSTRUCTOR_TAG : Int32 = 245

///|
/// OCaml's Closure_tag
pub const CLOSURE_TAG : Int32 = 247

///|
/// OCaml's Infix_tag
pub const INFIX_TAG : Int32 = 249

///|
/// OCaml's Abstract_tag
pub const ABSTRACT_TAG : Int32 = 251

///|
/// OCaml's String_tag
pub const STRING_TAG : Int32 = 252

///|
/// OCaml's Double_tag
pub const DOUBLE_TAG : Int32 = 253

// Ids and atoms ----------------------------------------------------------------

///|
/// Vmvalues.id_key
pub(all) enum IdKey {
  IdConstKey(Constant)
  IdVarKey(String)
  IdRelKey(Int32)
  IdEvarKey(Int32)
}

///|
/// Vmvalues.eq_id_key
pub fn eq_id_key(k1 : IdKey, k2 : IdKey) -> Bool {
  match (k1, k2) {
    (IdConstKey(c1), IdConstKey(c2)) => c1.user_equal(c2)
    (IdVarKey(id1), IdVarKey(id2)) => id1 == id2
    (IdRelKey(n1), IdRelKey(n2)) => n1 == n2
    (IdEvarKey(e1), IdEvarKey(e2)) => e1 == e2
    _ => false
  }
}

///|
/// Vmvalues.atom
pub(all) enum Atom {
  Aid(IdKey)
  Aind(Inductive)
  Asort(Sort)
}

// Structured constants -----------------------------------------------------------

///|
/// Vmvalues.reloc_table
pub type VmRelocTable = Array[(Int32, Int32)]

///|
/// Vmvalues.annot_switch
pub(all) struct AnnotSwitch {
  rtbl : Array[(Int32, Int32)]
  tailcall : Bool
  max_stack_size : Int32
}

///|
/// Vmvalues.structured_constant
pub(all) enum StructuredConstant {
  Const_sort(Sort)
  Const_ind(Inductive)
  Const_var(String)
  Const_evar(Int32)
  Const_b0(Int32)
  Const_univ_instance(Instance)
  Const_val(Value)
  Const_uint(Int64)
  Const_float(Double)
  Const_string(Bytes)
}

// Values ---------------------------------------------------------------------------

///|
/// Vmvalues.values (see the header for the meaning of each case).
pub enum Value {
  VInt(Int64)
  VBlock(Int32, FixedArray[Value])
  VClos(VmClos)
  VFix(FixBlock, Int32)
  VAtom(Atom)
  VFloat(Double)
  VString(Bytes)
  VArray(Parray[Value])
  VCodes(FixedArray[Int32])
  VSwitch(VSwitchRec)
  VAnnot(AnnotSwitch)
  VInst(Instance)
}

///|
/// A closure block other than a fixpoint: field 0 is [code], fields 2,
/// 3, ... are [env] (field 1, envofs, is always 2).
pub struct VmClos {
  mut code : Int32
  env : FixedArray[Value]
}

///|
/// A mutual fixpoint block: the code pointers of the functions, the free
/// variables and the code pointers of the types.
pub struct FixBlock {
  codes : FixedArray[Int32]
  fvs : FixedArray[Value]
  types : FixedArray[Int32]
}

///|
/// Vmvalues.vswitch
pub struct VSwitchRec {
  sw_type_code : Int32
  sw_code : Int32
  sw_annot : AnnotSwitch
  sw_stk : FixedArray[Value]
  sw_env : Value
}

///|
/// Vmvalues.crazy_val
pub let crazy_val : Value = VInt(0L)

///|
/// Shared immediates for the small integers (CONST0..3, CONSTINT, tags).
let vm_small_ints : FixedArray[Value] = FixedArray::makei(256, i => {
  VInt(i.to_int64())
})

///|
/// [Val_long n], shared for small [n].
pub fn val_long(n : Int64) -> Value {
  if n >= 0L && n < 256L {
    vm_small_ints[n.to_int()]
  } else {
    VInt(n)
  }
}

///|
/// [Val_int n]
pub fn val_int(n : Int32) -> Value {
  if n >= 0 && n < 256 {
    vm_small_ints[n]
  } else {
    VInt(n.to_int64())
  }
}

// The code arena ---------------------------------------------------------------------

///|
priv struct CodeArena {
  mut words : FixedArray[Int32]
  mut len : Int32
}

///|
let vm_arena : CodeArena = { words: FixedArray::make(65536, 0), len: 0, }

///|
/// The code arena (valid until the next [vm_code_append]).
pub fn vm_code() -> FixedArray[Int32] {
  vm_arena.words
}

///|
/// Copy [words] into the code arena and return its code pointer.
pub fn vm_code_append(words : ArrayView[Int32]) -> Int32 {
  let n = words.length()
  let start = vm_arena.len
  if start + n > vm_arena.words.length() {
    let mut cap = vm_arena.words.length() * 2
    while start + n > cap {
      cap = cap * 2
    }
    let nw = FixedArray::make(cap, 0)
    FixedArray::unsafe_blit(nw, 0, vm_arena.words, 0, start)
    vm_arena.words = nw
  }
  for i in 0..<n {
    vm_arena.words[start + i] = words[i]
  }
  vm_arena.len = start + n
  start
}

///|
/// rocq_accumulate: the code [ACCUMULATE] of accumulators.
pub let accumulate : Int32 = vm_code_append([OP_ACCUMULATE])

///|
/// rocq_makeaccu
pub fn mk_accu_code(i : Int32) -> Int32 {
  vm_code_append([OP_MAKEACCU, i])
}

///|
/// rocq_pushpop
pub fn mk_pop_stop_code(i : Int32) -> Int32 {
  if i == 0 {
    vm_code_append([OP_STOP])
  } else {
    vm_code_append([OP_POP, i, OP_STOP])
  }
}

///|
/// rocq_is_instruction
fn vm_is_instruction(pc : Int32, instr : Int32) -> Bool {
  vm_arena.words[pc] == instr
}

///|
/// rocq_int_tcode
pub fn int_tcode(pc : Int32, offset : Int32) -> Int32 {
  vm_arena.words[pc + offset]
}

// Atom tables ------------------------------------------------------------------------

///|
let atom_rel : Ref[FixedArray[Value]] = Ref(
  FixedArray::makei(40, i => VAtom(Aid(IdRelKey(i)))),
)

///|
/// Vmvalues.get_atom_rel: the global table of rels.
pub fn get_atom_rel() -> FixedArray[Value] {
  atom_rel.val
}

///|
fn realloc_atom_rel(n : Int32) -> Unit {
  let n = 2 * n + 0x100
  atom_rel.val = FixedArray::makei(n, i => VAtom(Aid(IdRelKey(i))))
}

///|
let relaccu_tbl : Ref[Array[Int32]] = Ref(
  Array::makei(atom_rel.val.length(), mk_accu_code),
)

///|
/// Vmvalues.relaccu_code
fn relaccu_code(i : Int32) -> Int32 {
  let len = relaccu_tbl.val.length()
  if i < len {
    relaccu_tbl.val[i]
  } else {
    realloc_atom_rel(i)
    let nl = atom_rel.val.length()
    let old = relaccu_tbl.val
    relaccu_tbl.val = Array::makei(nl, j => {
      if j < len {
        old[j]
      } else {
        mk_accu_code(j)
      }
    })
    relaccu_tbl.val[i]
  }
}

// Block helpers (the OCaml block view of values) -----------------------------------------

///|
/// [Is_block v]
pub fn is_block(v : Value) -> Bool {
  !(v is VInt(_))
}

///|
/// [Tag_val v]
pub fn tag_val(v : Value) -> Int32 {
  match v {
    VInt(_) => abort("Vmvalues.tag_val: immediate")
    VBlock(t, _) => t
    VClos(_) => CLOSURE_TAG
    VFix(_, i) => if i == 0 { CLOSURE_TAG } else { INFIX_TAG }
    VAtom(Aid(_)) => 0
    VAtom(Aind(_)) => 1
    VAtom(Asort(_)) => TYPE_ATOM_TAG
    VFloat(_) => DOUBLE_TAG
    VString(_) => STRING_TAG
    VArray(_) => 0
    VCodes(_) => ABSTRACT_TAG
    VSwitch(_) | VAnnot(_) | VInst(_) => 0
  }
}

///|
/// [Is_accu v] (rocq_interp.c): a block with Closure_tag.
pub fn is_accu(v : Value) -> Bool {
  match v {
    VClos(_) | VFix(_, 0) => true
    _ => false
  }
}

///|
/// [Code_val v]
pub fn code_val(v : Value) -> Int32 {
  match v {
    VClos(c) => c.code
    VFix(b, i) => b.codes[i]
    _ => abort("Vmvalues.code_val: not a closure")
  }
}

///|
/// [Field(v, i)] for the fields that hold values.
pub fn vm_field(v : Value, i : Int32) -> Value {
  match v {
    VBlock(_, f) => f[i]
    VClos(c) =>
      if i >= 2 {
        c.env[i - 2]
      } else if i == 1 {
        val_int(2)
      } else {
        abort("Vmvalues.vm_field: code field")
      }
    VFix(b, j) => {
      let n = b.codes.length()
      let k = 3 * j + i // field of the whole block
      let fv0 = 3 * n - 1
      if k >= fv0 + b.fvs.length() {
        VCodes(b.types)
      } else if k >= fv0 {
        b.fvs[k - fv0]
      } else if k % 3 == 1 {
        // envofs of the function k / 3
        val_int((n - k / 3) * 3 - 1)
      } else {
        abort("Vmvalues.vm_field: code field of a fixpoint")
      }
    }
    VAtom(_) | VSwitch(_) | VAnnot(_) | VInst(_) =>
      abort("Vmvalues.vm_field: opaque OCaml value")
    VInt(_) | VFloat(_) | VString(_) | VArray(_) | VCodes(_) =>
      abort("Vmvalues.vm_field: not a block of values")
  }
}

///|
/// [caml_modify(&Field(v, i), x)]
pub fn vm_set_field(v : Value, i : Int32, x : Value) -> Unit {
  match v {
    VBlock(_, f) => f[i] = x
    VClos(c) if i >= 2 => c.env[i - 2] = x
    _ => abort("Vmvalues.vm_set_field: not a mutable block")
  }
}

///|
/// [Wosize_val v]
pub fn wosize_val(v : Value) -> Int32 {
  match v {
    VBlock(_, f) => f.length()
    VClos(c) => c.env.length() + 2
    VFix(b, j) =>
      if j == 0 {
        3 * b.codes.length() + b.fvs.length()
      } else {
        3 * j
      }
    VCodes(t) => t.length()
    VArray(_) => 1
    _ => abort("Vmvalues.wosize_val")
  }
}

// Structured constants: equality and hashing ------------------------------------------------

///|
fn eq_structured_values(v1 : Value, v2 : Value) -> Bool {
  // (OCaml's [=], whose C implementation keeps the pairs of values still
  // to compare on an explicit stack: deep values, e.g. unary numbers, do
  // not exhaust the stack)
  let todo : Array[(Value, Value)] = [(v1, v2)]
  while todo.pop() is Some((v1, v2)) {
    if physical_equal(v1, v2) {
      continue
    }
    match (v1, v2) {
      (VInt(a), VInt(b)) => if a != b { return false }
      (VFloat(a), VFloat(b)) => if !float64_equal(a, b) { return false }
      (VString(a), VString(b)) => if a != b { return false }
      (VBlock(t1, f1), VBlock(t2, f2)) => {
        if t1 != t2 || f1.length() != f2.length() {
          return false
        }
        // from left to right
        for i = f1.length() - 1; i >= 0; i = i - 1 {
          todo.push((f1[i], f2[i]))
        }
      }
      _ => return false
    }
  }
  true
}

///|
/// [Hashtbl.hash] of a structured value (meaningful up to 10 nodes, as
/// OCaml's generic hash).
fn hash_structured_values(v : Value) -> Int32 {
  let queue : Array[Value] = [v]
  let mut h = 0
  let mut count = 0
  let mut i = 0
  while i < queue.length() && count < 10 {
    let x = queue[i]
    i += 1
    count += 1
    match x {
      VInt(n) => h = @clib.Combine::combine(h, n.to_int())
      VFloat(f) => h = @clib.Combine::combine(h, float64_hash(f))
      VString(s) => h = @clib.Combine::combine(h, pstring_hash(s))
      VBlock(t, f) => {
        h = @clib.Combine::combine(h, t)
        for y in f {
          queue.push(y)
        }
      }
      _ => ()
    }
  }
  h
}

///|
/// Vmvalues.eq_structured_constant
pub fn eq_structured_constant(
  c1 : StructuredConstant,
  c2 : StructuredConstant,
) -> Bool {
  match (c1, c2) {
    (Const_sort(s1), Const_sort(s2)) => s1 == s2
    (Const_ind(i1), Const_ind(i2)) => i1.user_equal(i2)
    (Const_var(id1), Const_var(id2)) => id1 == id2
    (Const_evar(e1), Const_evar(e2)) => e1 == e2
    (Const_b0(t1), Const_b0(t2)) => t1 == t2
    (Const_univ_instance(u1), Const_univ_instance(u2)) =>
      u1.quals == u2.quals && u1.univs == u2.univs
    (Const_val(v1), Const_val(v2)) => eq_structured_values(v1, v2)
    (Const_uint(i1), Const_uint(i2)) => i1 == i2
    (Const_float(f1), Const_float(f2)) => float64_equal(f1, f2)
    (Const_string(s1), Const_string(s2)) => pstring_equal(s1, s2)
    _ => false
  }
}

///|
/// Vmvalues.hash_structured_constant
pub fn hash_structured_constant(c : StructuredConstant) -> Int32 {
  let cs = @clib.Combine::combinesmall
  match c {
    Const_sort(s) => cs(1, s.hash())
    Const_ind(i) => cs(2, i.mind.user_hash() + i.idx)
    Const_var(id) => cs(3, id.hash())
    Const_evar(e) => cs(4, e)
    Const_b0(t) => cs(5, t)
    Const_univ_instance(u) => cs(6, u.hash())
    Const_val(v) => cs(7, hash_structured_values(v))
    Const_uint(i) => cs(8, uint63_hash(i))
    Const_float(f) => cs(9, float64_hash(f))
    Const_string(s) => cs(10, pstring_hash(s))
  }
}

///|
/// Vmvalues.eq_annot_switch
pub fn eq_annot_switch(a1 : AnnotSwitch, a2 : AnnotSwitch) -> Bool {
  a1.rtbl == a2.rtbl &&
  a1.tailcall == a2.tailcall &&
  a1.max_stack_size == a2.max_stack_size
}

///|
/// Vmvalues.hash_annot_switch
pub fn hash_annot_switch(a : AnnotSwitch) -> Int32 {
  let mut h1 = 0
  for p in a.rtbl {
    h1 = @clib.Combine::combine3(h1, p.0, p.1)
  }
  let h2 = if a.tailcall { 1 } else { 0 }
  @clib.Combine::combine3(h1, h2, a.max_stack_size)
}

///|
/// Sorts.raw_pr
fn vm_sort_raw_pr(s : Sort) -> @lib.Pp {
  match s {
    GSort(q, u) =>
      @lib.hov(
        0,
        @lib.str("Type@{γ" + q.to_string() + ";") +
        @lib.spc() +
        @lib.str(u.to_string() + "}"),
      )
    VSort(q, u) =>
      @lib.hov(
        0,
        @lib.str("Type@{" + q.to_string() + ";") +
        @lib.spc() +
        @lib.str(u.to_string() + "}"),
      )
    _ => @lib.str(s.to_string())
  }
}

///|
/// Vmvalues.pp_struct_const
pub fn pp_struct_const(c : StructuredConstant) -> @lib.Pp {
  match c {
    Const_sort(s) => vm_sort_raw_pr(s)
    Const_ind(ind) => ind.mind.print() + @lib.str("#") + @lib.int(ind.idx)
    Const_var(id) => @lib.str("Var(") + @lib.str(id) + @lib.str(")")
    Const_evar(e) => @lib.str("Evar(") + @lib.int(e) + @lib.str(")")
    Const_b0(i) => @lib.int(i)
    Const_univ_instance(u) => @lib.str(u.to_string())
    Const_val(_) => @lib.str("(value)")
    Const_uint(i) => @lib.str(uint63_to_string(i))
    Const_float(f) => @lib.str(float64_to_string(f))
    Const_string(s) => @lib.str(gl_quoted(s))
  }
}

// Zippers and kinds -----------------------------------------------------------------------

///|
/// Vmvalues.zipper. [arguments] are accumulator or partial application
/// closures, whose fields 3, 4, ... are the arguments.
pub enum VZipper {
  VZapp(Value)
  /// might be empty
  VZfix(Value, Value)
  VZswitch(VSwitchRec)
  /// index of the projection as in Projection.Repr
  VZproj(Int32)
}

///|
/// Values.kind, instantiated as Vmvalues.kind.
pub enum VKind {
  Vprod(Value)
  Vfun(Value)
  Vfix(Value, Value?)
  Vcofix(Value, Value, Value?)
  Vconst(Int64)
  Vblock(Value)
  Vfloat64(Double)
  Vstring(Bytes)
  Varray(Parray[Value])
  Vaccu(Atom, @list.List[VZipper])
}

// Functions over arguments ------------------------------------------------------------------

///|
/// Vmvalues.nargs
pub fn vm_nargs(args : Value) -> Int32 {
  wosize_val(args) - 3
}

///|
/// Vmvalues.arg
pub fn vm_arg(args : Value, i : Int32) -> Value raise @clib.InvalidArgument {
  if 0 <= i && i < vm_nargs(args) {
    vm_field(args, i + 3)
  } else {
    raise @clib.InvalidArgument(
      "Vm.arg size = " + vm_nargs(args).to_string() + " acces " + i.to_string(),
    )
  }
}

///|
fn arg_unsafe(args : Value, i : Int32) -> Value {
  vm_field(args, i + 3)
}

// Destructors ----------------------------------------------------------------------------------

///|
/// Vmvalues.uni_instance
pub fn uni_instance(v : Value) -> Instance {
  match v {
    VInst(u) => u
    _ => abort("Vmvalues.uni_instance: not an instance")
  }
}

///|
fn vm_whd_accu(a : Value, stk : @list.List[VZipper]) -> VKind {
  let mut a = a
  let mut stk = stk
  while true {
    let stk1 = if wosize_val(a) == 3 { stk } else { stk.prepend(VZapp(a)) }
    let at = vm_field(a, 2)
    match at {
      VAtom(Asort(s)) =>
        match stk1 {
          Empty => return Vaccu(Asort(s), stk1)
          More(VZapp(args), tail=Empty) => {
            guard vm_nargs(args) == 1 else { abort("Vmvalues.whd_accu") }
            let inst = uni_instance(arg_unsafe(args, 0))
            let s = subst_instance_sort(inst, s)
            return Vaccu(Asort(s), @list.List([]))
          }
          _ => abort("Vmvalues.whd_accu")
        }
      VAtom(at) => return Vaccu(at, stk1)
      VBlock(PROJ_TAG, f) => {
        let zproj = match f[0] {
          VInt(n) => VZproj(n.to_int())
          _ => abort("Vmvalues.whd_accu: projection")
        }
        a = f[1]
        stk = stk1.prepend(zproj)
      }
      VBlock(FIX_APP_TAG, f) => {
        let fa = f[1]
        let zfix = VZfix(vm_field(fa, 2), fa)
        a = f[0]
        stk = stk1.prepend(zfix)
      }
      VBlock(SWITCH_TAG, f) => {
        let zswitch = match f[1] {
          VSwitch(sw) => VZswitch(sw)
          _ => abort("Vmvalues.whd_accu: switch")
        }
        a = f[0]
        stk = stk1.prepend(zswitch)
      }
      VBlock(COFIX_TAG, f) => {
        let vcfx = f[0]
        let to_up = a
        match stk1 {
          Empty => return Vcofix(vcfx, to_up, None)
          More(VZapp(args), tail=Empty) =>
            return Vcofix(vcfx, to_up, Some(args))
          _ => abort("Vmvalues.whd_accu: cofix")
        }
      }
      VBlock(COFIX_EVALUATED_TAG, f) => {
        let vcofix = f[0]
        let res = a
        match stk1 {
          Empty => return Vcofix(vcofix, res, None)
          More(VZapp(args), tail=Empty) =>
            return Vcofix(vcofix, res, Some(args))
          _ => abort("Vmvalues.whd_accu: cofix")
        }
      }
      _ =>
        abort(
          "Failed to parse VM value. Tag = " + tag_val(at).to_string() + ".",
        )
    }
  }
  abort("unreachable")
}

///|
/// Vmvalues.vm_closure_kind
priv enum VmClosureKind {
  VCfun // closure, or fixpoint applied past the recursive argument
  VCfix // unapplied fixpoint
  VCfix_partial // partially applied fixpoint, but not sufficiently for recursion
  VCaccu // accumulator
}

///|
/// rocq_kind_of_closure
fn kind_of_closure(v : Value) -> VmClosureKind {
  let mut c = code_val(v)
  let mut is_app = false
  if vm_is_instruction(c, OP_GRAB) {
    return VCfun
  }
  if vm_is_instruction(c, OP_RESTART) {
    is_app = true
    c += 1
  }
  if vm_is_instruction(c, OP_GRABREC) {
    return if is_app { VCfix_partial } else { VCfix }
  }
  if vm_is_instruction(c, OP_MAKEACCU) {
    return VCaccu
  }
  VCfun
}

///|
/// rocq_is_accumulate_code
fn is_accumulate(code : Int32) -> Bool {
  vm_is_instruction(code, OP_ACCUMULATE)
}

///|
/// Vmvalues.whd_val
pub fn vm_whd_val(v : Value) -> VKind {
  match v {
    VInt(n) => Vconst(n)
    VBlock(0, _) => Vprod(v)
    VArray(t) => Varray(t)
    VClos(c) if is_accumulate(c.code) => vm_whd_accu(v, @list.List([]))
    VClos(_) | VFix(_, _) =>
      match kind_of_closure(v) {
        VCfun => Vfun(v)
        VCfix => Vfix(v, None)
        VCfix_partial => Vfix(vm_field(v, 2), Some(v))
        VCaccu =>
          Vaccu(Aid(IdRelKey(int_tcode(code_val(v), 1))), @list.List([]))
      }
    VFloat(f) => Vfloat64(f)
    VString(s) => Vstring(s)
    _ => Vblock(v)
  }
}

// Constructors -------------------------------------------------------------------------------------

///|
/// obj_of_atom, for an atom given as a value (an [atom] or an atom block).
pub fn val_of_atom_value(a : Value) -> Value {
  VClos({ code: accumulate, env: [a], })
}

///|
/// Vmvalues.val_of_atom
pub fn val_of_atom(a : Atom) -> Value {
  val_of_atom_value(VAtom(a))
}

///|
/// Vmvalues.val_of_str_const
pub fn val_of_str_const(c : StructuredConstant) -> Value {
  match c {
    Const_sort(s) => val_of_atom(Asort(s))
    Const_ind(ind) => val_of_atom(Aind(ind))
    Const_var(id) => val_of_atom(Aid(IdVarKey(id)))
    Const_evar(e) => val_of_atom(Aid(IdEvarKey(e)))
    Const_b0(tag) => val_int(tag)
    Const_univ_instance(u) => VInst(u)
    Const_val(v) => v
    Const_uint(i) => val_long(i)
    Const_float(f) => VFloat(f)
    Const_string(s) => VString(s)
  }
}

///|
/// Vmvalues.val_of_block
pub fn val_of_block(tag : Int32, args : FixedArray[Value]) -> Value {
  VBlock(tag, args)
}

///|
/// Vmvalues.val_of_int
pub fn val_of_int(i : Int32) -> Value {
  val_int(i)
}

///|
/// Vmvalues.val_of_uint
pub fn val_of_uint(i : Int64) -> Value {
  val_long(i)
}

///|
/// Vmvalues.val_of_float
pub fn val_of_float(f : Double) -> Value {
  VFloat(f)
}

///|
/// Vmvalues.val_of_string
pub fn val_of_string(s : Bytes) -> Value {
  VString(s)
}

///|
/// Vmvalues.val_of_proj
pub fn val_of_proj(kn : Int32, v : Value) -> Value {
  val_of_atom_value(VBlock(PROJ_TAG, [val_int(kn), v]))
}

///|
/// Vmvalues.idkey_tbl: one accumulator per key, so that equal keys give
/// physically equal values.
priv struct IdKeyTables {
  consts : @hashmap.HashMap[KerName, Array[(Constant, Value)]]
  vars : @hashmap.HashMap[String, Value]
  rels : @hashmap.HashMap[Int32, Value]
  evars : @hashmap.HashMap[Int32, Value]
}

///|
let idkey_tbl : IdKeyTables = {
  consts: @hashmap.HashMap([], capacity=31),
  vars: @hashmap.HashMap([], capacity=31),
  rels: @hashmap.HashMap([], capacity=31),
  evars: @hashmap.HashMap([], capacity=31),
}

///|
/// Vmvalues.val_of_rel
pub fn val_of_rel(k : Int32) -> Value {
  match idkey_tbl.rels.get(k) {
    Some(v) => v
    None => {
      let v = val_of_atom(Aid(IdRelKey(k)))
      idkey_tbl.rels.set(k, v)
      v
    }
  }
}

///|
/// Vmvalues.val_of_named
pub fn val_of_named(id : String) -> Value {
  match idkey_tbl.vars.get(id) {
    Some(v) => v
    None => {
      let v = val_of_atom(Aid(IdVarKey(id)))
      idkey_tbl.vars.set(id, v)
      v
    }
  }
}

///|
/// Vmvalues.val_of_constant
pub fn val_of_constant(c : Constant) -> Value {
  let l = match idkey_tbl.consts.get(c.user) {
    Some(l) => l
    None => {
      let l = []
      idkey_tbl.consts.set(c.user, l)
      l
    }
  }
  for p in l {
    if p.0.user_equal(c) {
      return p.1
    }
  }
  let v = val_of_atom(Aid(IdConstKey(c)))
  l.push((c, v))
  v
}

///|
/// Vmvalues.val_of_evar
pub fn val_of_evar(evk : Int32) -> Value {
  match idkey_tbl.evars.get(evk) {
    Some(v) => v
    None => {
      let v = val_of_atom(Aid(IdEvarKey(evk)))
      idkey_tbl.evars.set(evk, v)
      v
    }
  }
}

///|
/// Vmvalues.val_of_annot_switch
pub fn val_of_annot_switch(a : AnnotSwitch) -> Value {
  VAnnot(a)
}

// Products ---------------------------------------------------------------------------------------------

///|
/// Vmvalues.dom
pub fn vm_dom(p : Value) -> Value {
  vm_field(p, 0)
}

///|
/// Vmvalues.codom
pub fn vm_codom(p : Value) -> Value {
  vm_field(p, 1)
}

// Functions -------------------------------------------------------------------------------------------

///|
/// rocq_closure_arity
pub fn closure_arity(clos : Value) -> Int32 {
  let mut c = code_val(clos)
  if vm_is_instruction(c, OP_RESTART) {
    c += 1
    if vm_is_instruction(c, OP_GRAB) {
      return 4 + int_tcode(c, 1) - wosize_val(clos)
    } else {
      if wosize_val(clos) != 3 {
        abort("Rocq Values : rocq_closure_arity")
      }
      return 1
    }
  }
  if vm_is_instruction(c, OP_GRAB) {
    return 1 + int_tcode(c, 1)
  }
  1
}

///|
/// Vmvalues.fun_code
pub fn fun_code(v : Value) -> Int32 {
  code_val(v)
}

// Fixpoints --------------------------------------------------------------------------------------------

///|
fn fix_block(v : Value) -> (FixBlock, Int32) {
  match v {
    VFix(b, i) => (b, i)
    _ => abort("Vmvalues: not a fixpoint")
  }
}

///|
/// rocq_current_fix
pub fn current_fix(v : Value) -> Int32 {
  fix_block(v).1
}

///|
/// Vmvalues.first_fix
pub fn first_fix(v : Value) -> Value {
  let (b, i) = fix_block(v)
  if i == 0 {
    v
  } else {
    VFix(b, 0)
  }
}

///|
/// Vmvalues.fix_env (rocq_last_fix)
pub fn fix_env(v : Value) -> Value {
  let (b, i) = fix_block(v)
  let n = b.codes.length()
  if i == n - 1 {
    v
  } else {
    VFix(b, n - 1)
  }
}

///|
/// Vmvalues.fix_types
pub fn fix_types(v : Value) -> FixedArray[Int32] {
  fix_block(v).0.types
}

///|
/// Vmvalues.cofix_types: the last field of the cofixpoint function.
pub fn cofix_types(v : Value) -> FixedArray[Int32] {
  match v {
    VClos(c) =>
      match c.env[c.env.length() - 1] {
        VCodes(t) => t
        _ => abort("Vmvalues.cofix_types")
      }
    _ => abort("Vmvalues.cofix_types")
  }
}

///|
fn unsafe_rec_arg(b : FixBlock, i : Int32) -> Int32 {
  int_tcode(b.codes[i], 1)
}

///|
/// Vmvalues.rec_args
pub fn rec_args(vf : Value) -> Array[Int32] {
  let (b, _) = fix_block(vf)
  Array::makei(b.types.length(), i => unsafe_rec_arg(b, i))
}

///|
/// Vmvalues.check_fix
pub fn vm_check_fix(f1 : Value, f2 : Value) -> Bool {
  let (b1, i1) = fix_block(f1)
  let (b2, i2) = fix_block(f2)
  // Checking starting point
  if i1 == i2 {
    let n = b1.types.length()
    // Checking number of definitions
    if n == b2.types.length() {
      // Checking recursive arguments
      for i in 0..<n {
        if unsafe_rec_arg(b1, i) != unsafe_rec_arg(b2, i) {
          return false
        }
      }
      true
    } else {
      false
    }
  } else {
    false
  }
}

///|
/// Vmvalues.mk_fix_body: the bodies of the fixpoint, where the recursive
/// calls are the rels [k], ..., [k + ndef - 1].
pub fn mk_fix_body(k : Int32, ndef : Int32, fb : Value) -> Array[Value] {
  let (b, _) = fix_block(fb)
  // Obj.dup, with the code fields replaced by MAKEACCU codes
  let e : FixBlock = {
    codes: FixedArray::makei(b.codes.length(), i => {
      if i < ndef {
        relaccu_code(k + i)
      } else {
        b.codes[i]
      }
    }),
    fvs: b.fvs,
    types: b.types,
  }
  let env = fix_env(VFix(e, 0))
  Array::makei(ndef, i => {
    let c = b.codes[i] + 2
    VClos({ code: c, env: [env], })
  })
}

// Cofixpoints ------------------------------------------------------------------------------------------

///|
fn get_fcofix(vcf : Value, i : Int32) -> Value {
  match vm_whd_val(vm_field(vcf, i + 2)) {
    Vcofix(vcfi, _, _) => vcfi
    _ => abort("Vmvalues.get_fcofix")
  }
}

///|
fn same_closure(v1 : Value, v2 : Value) -> Bool {
  match (v1, v2) {
    (VClos(c1), VClos(c2)) => physical_equal(c1, c2)
    _ => physical_equal(v1, v2)
  }
}

///|
/// Vmvalues.current_cofix
pub fn current_cofix(vcf : Value) -> Int32 {
  let ndef = cofix_types(vcf).length()
  for pos in 0..<ndef {
    if same_closure(get_fcofix(vcf, pos), vcf) {
      return pos
    }
  }
  abort("Vmvalues.current_cofix")
}

///|
/// Vmvalues.check_cofix
pub fn vm_check_cofix(vcf1 : Value, vcf2 : Value) -> Bool {
  current_cofix(vcf1) == current_cofix(vcf2) &&
  cofix_types(vcf1).length() == cofix_types(vcf2).length()
}

///|
/// Vmvalues.mk_cofix_body
pub fn mk_cofix_body(
  apply_varray : (Value, FixedArray[Value]) -> Value raise @lib.Break,
  k : Int32,
  ndef : Int32,
  vcf : Value,
) -> Array[Value] raise @lib.Break {
  let c = match vcf {
    VClos(c) => c
    _ => abort("Vmvalues.mk_cofix_body")
  }
  let e : VmClos = { code: c.code, env: c.env.copy(), }
  for i in 0..<ndef {
    e.env[i] = val_of_rel(k + i)
  }
  let ev = VClos(e)
  let res = []
  for i in 0..<ndef {
    let vcfi = get_fcofix(vcf, i)
    e.code = fun_code(vcfi)
    let atom = VBlock(COFIX_TAG, [val_int(0)])
    let self = val_of_atom_value(atom)
    res.push(apply_varray(ev, [self]))
  }
  res
}

// Blocks ------------------------------------------------------------------------------------------------

///|
/// Vmvalues.btag
pub fn btag(b : Value) -> Int32 {
  tag_val(b)
}

///|
/// Vmvalues.bsize
pub fn bsize(b : Value) -> Int32 {
  wosize_val(b)
}

///|
/// Vmvalues.bfield
pub fn bfield(b : Value, i : Int32) -> Value raise @clib.InvalidArgument {
  if 0 <= i && i < bsize(b) {
    vm_field(b, i)
  } else {
    raise @clib.InvalidArgument("Vm.bfield")
  }
}

// Switches ----------------------------------------------------------------------------------------------

///|
/// Vmvalues.check_switch
pub fn check_switch(sw1 : VSwitchRec, sw2 : VSwitchRec) -> Bool {
  sw1.sw_annot.rtbl == sw2.sw_annot.rtbl
}

///|
/// Vmvalues.branch_arg
pub fn branch_arg(k : Int32, ta : (Int32, Int32)) -> Value {
  let (tag, arity) = ta
  if arity == 0 {
    val_int(tag)
  } else if tag < LAST_NON_CONSTANT_CONSTRUCTOR_TAG {
    VBlock(tag, FixedArray::makei(arity, i => val_of_rel(k + i)))
  } else {
    let f = FixedArray::make(arity + 1, crazy_val)
    f[0] = val_int(tag - LAST_NON_CONSTANT_CONSTRUCTOR_TAG)
    for i in 1..<(arity + 1) {
      f[i] = val_of_rel(k + i - 1)
    }
    VBlock(LAST_NON_CONSTANT_CONSTRUCTOR_TAG, f)
  }
}

// Printing ------------------------------------------------------------------------------------------------

///|
/// Vmvalues.pr_atom
pub fn pr_atom(a : Atom) -> @lib.Pp {
  match a {
    Aid(c) =>
      @lib.str("Aid(") +
      (match c {
        IdConstKey(c) => c.print()
        IdRelKey(i) => @lib.str("#") + @lib.int(i)
        _ => @lib.str("...")
      }) +
      @lib.str(")")
    Aind(ind) =>
      @lib.str("Aind(") +
      ind.mind.print() +
      @lib.str("#") +
      @lib.int(ind.idx) +
      @lib.str(")")
    Asort(_) => @lib.str("Asort(")
  }
}

///|
/// Vmvalues.pr_kind
pub fn pr_kind(w : VKind) -> @lib.Pp {
  match w {
    Vprod(_) => @lib.str("Vprod")
    Vfun(_) => @lib.str("Vfun")
    Vfix(_, _) => @lib.str("Vfix")
    Vcofix(_, _, _) => @lib.str("Vcofix")
    // an OCaml int: the uint63 immediates of 2^62 and above are negative
    Vconst(i) => {
      let i = if i >= 0x4000000000000000L { i - 0x8000000000000000L } else { i }
      @lib.str("Vconst(" + i.to_string() + ")")
    }
    Vblock(_) => @lib.str("Vblock")
    Vfloat64(f) => @lib.str("Vfloat64(" + float64_to_string(f) + ")")
    Vstring(s) => @lib.str("Vstring(" + gl_quoted(s) + ")")
    Varray(_) => @lib.str("Varray")
    Vaccu(a, stk) =>
      @lib.str("Vaccu(") +
      pr_atom(a) +
      @lib.str(", ") +
      pr_stack(stk) +
      @lib.str(")")
  }
}

///|
/// Vmvalues.pr_stack
pub fn pr_stack(stk : @list.List[VZipper]) -> @lib.Pp {
  match stk {
    Empty => @lib.str("[]")
    More(s, tail=stk) => pr_zipper(s) + @lib.str(" :: ") + pr_stack(stk)
  }
}

///|
fn pr_zipper(z : VZipper) -> @lib.Pp {
  match z {
    VZapp(args) =>
      @lib.str("Zapp(len = ") + @lib.int(vm_nargs(args)) + @lib.str(")")
    VZfix(_, args) =>
      @lib.str("Zfix(..., len=") + @lib.int(vm_nargs(args)) + @lib.str(")")
    VZswitch(_) => @lib.str("Zswitch(...)")
    VZproj(n) => @lib.str("Zproj(") + @lib.int(n) + @lib.str(")")
  }
}
