// Port of kernel/vmbytecodes.ml: the bytecode instructions of the VM, as
// produced by the compiler (vmbytegen.mbt) and emitted as words by
// vmemitcodes.mbt.
//
// Deviations:
// - The module [Label] is the functions [label_create] and
//   [reset_label_counter] over the global counter [vm_label_counter];
//   [Label.no] is [LABEL_NO]. Not in upstream: [get_label_counter] /
//   [set_label_counter], used to save and restore the counter around the
//   on-demand compilation of a constant inside another compilation
//   (vmlibrary.mbt).
// - [bytecodes] (an OCaml list) is [@list.List[Instruction]]; [pp_bytecodes]
//   is a loop (the upstream recursion is not a tail call).
// - [pconstant] is [(Constant, Instance)].

///|
/// Vmbytecodes.Label.t
pub type VmLabel = Int32

///|
/// Vmbytecodes.Label.no
pub const LABEL_NO : Int32 = -1

///|
/// Vmbytecodes.Label.counter
let vm_label_counter : Ref[Int32] = Ref(LABEL_NO)

///|
/// Vmbytecodes.Label.create
pub fn label_create() -> Int32 {
  vm_label_counter.val = vm_label_counter.val + 1
  vm_label_counter.val
}

///|
/// Vmbytecodes.Label.reset_label_counter
pub fn reset_label_counter() -> Unit {
  vm_label_counter.val = LABEL_NO
}

///|
/// Not in upstream: the current value of the label counter (see the header).
pub fn get_label_counter() -> Int32 {
  vm_label_counter.val
}

///|
/// Not in upstream: restore the label counter (see the header).
pub fn set_label_counter(n : Int32) -> Unit {
  vm_label_counter.val = n
}

///|
/// Vmbytecodes.caml_prim: the primitives implemented by calling the
/// runtime instead of a dedicated VM instruction.
#derive(Eq, Hash, Debug)
pub(all) enum CamlPrim {
  CAML_Arraymake
  CAML_Arrayget
  CAML_Arraydefault
  CAML_Arrayset
  CAML_Arraycopy
  CAML_Arraylength
  CAML_Stringmake
  CAML_Stringlength
  CAML_Stringget
  CAML_Stringsub
  CAML_Stringcat
  CAML_Stringcompare
}

///|
/// Vmbytecodes.instruction
pub(all) enum Instruction {
  Klabel(Int32)
  /// accu = sp[n]
  Kacc(Int32)
  /// accu = rocq_env[n]
  Kenvacc(Int32)
  /// accu = &rocq_env[n]
  Koffsetclosure(Int32)
  /// sp = accu :: sp
  Kpush
  /// sp = skipn n sp
  Kpop(Int32)
  /// sp = pc :: rocq_env :: rocq_extra_args :: sp ; rocq_extra_args = 0
  Kpush_retaddr(Int32)
  /// number of arguments (arguments on top of stack)
  Kshort_apply(Int32)
  /// number of arguments (arguments on top of stack)
  Kapply(Int32)
  /// number of arguments, slot size
  Kappterm(Int32, Int32)
  /// slot size
  Kreturn(Int32)
  Kjump
  Krestart
  /// number of arguments
  Kgrab(Int32)
  /// rec arg
  Kgrabrec(Int32)
  /// label, number of free variables
  Kclosure(Int32, Int32)
  /// nb fv, init, lbl types, lbl bodies
  Kclosurerec(Int32, Int32, Array[Int32], Array[Int32])
  /// nb fv, init, lbl types, lbl bodies
  Kclosurecofix(Int32, Int32, Array[Int32], Array[Int32])
  Kgetglobal(Constant)
  Ksubstinstance(Instance)
  Kconst(StructuredConstant)
  /// size, tag: allocate a block. Index 0 is accu, all others are popped
  /// from the top of the stack
  Kmakeblock(Int32, Int32)
  Kmakeswitchblock(Int32, Int32, AnnotSwitch, Int32)
  /// consts, blocks
  Kswitch(Array[Int32], Array[Int32])
  Kpushfields(Int32)
  /// accu = accu[n]
  Kfield(Int32)
  /// accu[n] = sp[0] ; sp = pop sp
  Ksetfield(Int32)
  Kstop
  Ksequence(@list.List[Instruction])
  Kproj(Int32)
  Kensurestackcapacity(Int32)
  /// jump to label
  Kbranch(Int32)
  Kprim(CPrimitive, (Constant, Instance))
  Kcamlprim(CamlPrim, Int32)
}

///|
/// Vmbytecodes.bytecodes
pub type Bytecodes = @list.List[Instruction]

///|
/// Vmbytecodes.fv_elem
#derive(Eq, Debug)
pub(all) enum FvElem {
  FVnamed(String)
  FVrel(Int32)
}

///|
/// Vmbytegen.Fv_elem.compare
pub impl Compare for FvElem with fn compare(e1, e2) {
  match (e1, e2) {
    (FVnamed(id1), FVnamed(id2)) => id1.compare(id2)
    (FVnamed(_), FVrel(_)) => -1
    (FVrel(_), FVnamed(_)) => 1
    (FVrel(r1), FVrel(r2)) => r1.compare(r2)
  }
}

///|
/// Vmbytecodes.fv
pub type Fv = Array[FvElem]

///|
/// Vmbytecodes.caml_prim_to_prim
pub fn caml_prim_to_prim(p : CamlPrim) -> CPrimitive {
  match p {
    CAML_Arraymake => Arraymake
    CAML_Arrayget => Arrayget
    CAML_Arraydefault => Arraydefault
    CAML_Arrayset => Arrayset
    CAML_Arraycopy => Arraycopy
    CAML_Arraylength => Arraylength
    CAML_Stringmake => Stringmake
    CAML_Stringlength => Stringlength
    CAML_Stringget => Stringget
    CAML_Stringsub => Stringsub
    CAML_Stringcat => Stringcat
    CAML_Stringcompare => Stringcompare
  }
}

///|
/// Vmbytecodes.pp_lbl
fn vm_pp_lbl(lbl : Int32) -> @lib.Pp {
  @lib.str("L") + @lib.int(lbl)
}

///|
/// Vmbytecodes.pp_fv_elem
pub fn pp_fv_elem(fv : FvElem) -> @lib.Pp {
  match fv {
    FVnamed(id) => @lib.str("FVnamed(") + @lib.str(id) + @lib.str(")")
    FVrel(i) => @lib.str("Rel(") + @lib.int(i) + @lib.str(")")
  }
}

///|
fn vm_pp_lbls(l : Array[Int32]) -> @lib.Pp {
  @lib.prlist_with_sep(@lib.spc, vm_pp_lbl, @list.List(l))
}

///|
/// Vmbytecodes.pp_instr
fn vm_pp_instr(i : Instruction) -> @lib.Pp {
  let str = @lib.str
  let int = @lib.int
  match i {
    Klabel(_) | Ksequence(_) => abort("Vmbytecodes.pp_instr")
    Kacc(n) => str("acc ") + int(n)
    Kenvacc(n) => str("envacc ") + int(n)
    Koffsetclosure(n) => str("offsetclosure ") + int(n)
    Kpush => str("push")
    Kpop(n) => str("pop ") + int(n)
    Kpush_retaddr(lbl) => str("push_retaddr ") + vm_pp_lbl(lbl)
    Kshort_apply(n) => str("short_apply ") + int(n)
    Kapply(n) => str("apply ") + int(n)
    Kappterm(n, m) => str("appterm ") + int(n) + str(", ") + int(m)
    Kreturn(n) => str("return ") + int(n)
    Kjump => str("jump")
    Krestart => str("restart")
    Kgrab(n) => str("grab ") + int(n)
    Kgrabrec(n) => str("grabrec ") + int(n)
    Kclosure(lbl, n) => str("closure ") + vm_pp_lbl(lbl) + str(", ") + int(n)
    Kclosurerec(fv, init, lblt, lblb) =>
      @lib.hv(
        1,
        str("closurerec ") +
        int(fv) +
        str(", ") +
        int(init) +
        str(" types = ") +
        vm_pp_lbls(lblt) +
        str(" bodies = ") +
        vm_pp_lbls(lblb),
      )
    Kclosurecofix(fv, init, lblt, lblb) =>
      @lib.hv(
        1,
        str("closurecofix ") +
        int(fv) +
        str(", ") +
        int(init) +
        str(" types = ") +
        vm_pp_lbls(lblt) +
        str(" bodies = ") +
        vm_pp_lbls(lblb),
      )
    Kgetglobal(idu) => str("getglobal ") + idu.print()
    Ksubstinstance(u) => str("subst_instance ") + str(u.to_string())
    Kconst(sc) => str("const ") + pp_struct_const(sc)
    Kmakeblock(n, m) => str("makeblock ") + int(n) + str(", ") + int(m)
    Kmakeswitchblock(lblt, lbls, _, sz) =>
      str("makeswitchblock ") +
      vm_pp_lbl(lblt) +
      str(", ") +
      vm_pp_lbl(lbls) +
      str(", ") +
      int(sz)
    Kswitch(lblc, lblb) =>
      @lib.hv(
        1,
        str("switch ") + vm_pp_lbls(lblc) + str(" | ") + vm_pp_lbls(lblb),
      )
    Kpushfields(n) => str("pushfields ") + int(n)
    Kfield(n) => str("field ") + int(n)
    Ksetfield(n) => str("setfield ") + int(n)
    Kstop => str("stop")
    Kbranch(lbl) => str("branch ") + vm_pp_lbl(lbl)
    Kproj(p) => str("proj ") + int(p)
    Kensurestackcapacity(size) => str("growstack ") + int(size)
    Kprim(op, id) => str(op.to_string()) + str(" ") + id.0.print()
    Kcamlprim(op, lbl) =>
      str("camlcall ") +
      str(caml_prim_to_prim(op).to_string()) +
      str(", branch ") +
      vm_pp_lbl(lbl) +
      str(" on accu")
  }
}

///|
/// Vmbytecodes.pp_bytecodes
pub fn pp_bytecodes(c : @list.List[Instruction]) -> @lib.Pp {
  let out : Array[@lib.Pp] = [@lib.str("")]
  // the lists still to print, innermost first
  let todo : Array[@list.List[Instruction]] = [c]
  while todo.pop() is Some(l) {
    match l {
      Empty => ()
      More(Klabel(lbl), tail=c) => {
        out.push(@lib.str("L") + @lib.int(lbl) + @lib.str(":") + @lib.fnl())
        todo.push(c)
      }
      More(Ksequence(l), tail=c) => {
        todo.push(c)
        todo.push(l)
      }
      More(i, tail=c) => {
        out.push(vm_pp_instr(i) + @lib.fnl())
        todo.push(c)
      }
    }
  }
  @lib.seq(out)
}
