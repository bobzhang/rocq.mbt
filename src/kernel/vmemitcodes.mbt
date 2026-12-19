// Port of kernel/vmemitcodes.ml: the emission of bytecode instructions
// (vmbytecodes.mbt) as VM code, with relocations, and the patching of the
// relocations that makes the code executable.
//
// Code is a sequence of 32-bit words, one per OCaml [out_word]/[out_int]
// (an opcode or an operand), as the C interpreter reads it (upstream's
// [rocq_tcode_of_code] then replaces each opcode by the address of its
// implementation, a threaded code that the interpreter port does not use:
// [patch] only copies the words into the code arena with [vm_code_append]).
// Label operands keep upstream's conventions: the displacement, in words,
// from an origin to the label; the origin is the word holding the operand,
// except for CLOSUREREC/CLOSURECOFIX (the first word of the type labels for
// the types, the first word of the body labels for the bodies) and SWITCH
// (the first word of the label table, for all the labels).
//
// Deviations:
// - [emitcodes] is an array of words ([FixedArray[Int]]) rather than a
//   compressed string: the code is not stored in .vo files here (the VM
//   code of constants is compiled on demand, vmlibrary.mbt), so
//   [compress_code]/[decompress_code], the byte encoding of [Positions] and
//   the hash-consing of the code string ([CString.hcons]) are not ported:
//   [tp_pos] is the array of the word positions of the relocations, in
//   increasing order.
// - [out_word] raises [too_large_code] when the code exceeds
//   [vm_max_code_words] words (upstream: [Sys.max_string_length] bytes).
// - [RelocTable] (a [Hashtbl] with [eq_reloc_info]/[hash_reloc_info]) is
//   a [@hashmap.HashMap] through the [Eq]/[Hash] instances of [RelocInfo],
//   which use them.
// - [Reloc.t] is [Reloc], [NonSubstReloc.t] is [NonSubstReloc]; their
//   functions are [reloc_to_reloc], [reloc_subst] and
//   [non_subst_reloc_to_reloc].
// - ['a pbody_code] is [PBodyCode[A]], [body_code] is [BodyCode].
// - [patch] returns the code pointer (an index into the code arena) and the
//   free variables; its callback may raise (error-polymorphic).

///|
/// Vmemitcodes.reloc_info: relocation information.
pub(all) enum RelocInfo {
  Reloc_annot(AnnotSwitch)
  Reloc_const(StructuredConstant)
  Reloc_getglobal(Constant)
  Reloc_caml_prim(CamlPrim)
}

///|
/// Vmemitcodes.eq_reloc_info
pub fn eq_reloc_info(r1 : RelocInfo, r2 : RelocInfo) -> Bool {
  match (r1, r2) {
    (Reloc_annot(sw1), Reloc_annot(sw2)) => eq_annot_switch(sw1, sw2)
    (Reloc_annot(_), _) => false
    (Reloc_const(c1), Reloc_const(c2)) => eq_structured_constant(c1, c2)
    (Reloc_const(_), _) => false
    (Reloc_getglobal(c1), Reloc_getglobal(c2)) => c1.user_equal(c2)
    (Reloc_getglobal(_), _) => false
    (Reloc_caml_prim(p1), Reloc_caml_prim(p2)) =>
      caml_prim_to_prim(p1) == caml_prim_to_prim(p2)
    (Reloc_caml_prim(_), _) => false
  }
}

///|
/// Vmemitcodes.hash_reloc_info
pub fn hash_reloc_info(r : RelocInfo) -> Int32 {
  let cs = @clib.Combine::combinesmall
  match r {
    Reloc_annot(sw) => cs(1, hash_annot_switch(sw))
    Reloc_const(c) => cs(2, hash_structured_constant(c))
    Reloc_getglobal(c) => cs(3, c.user_hash())
    Reloc_caml_prim(p) => cs(4, Hash::hash(caml_prim_to_prim(p)))
  }
}

///|
/// RelocTable's equality.
pub impl Eq for RelocInfo with fn equal(r1, r2) {
  eq_reloc_info(r1, r2)
}

///|
/// RelocTable's hash.
pub impl Hash for RelocInfo with fn hash_combine(self, hasher) {
  hasher.combine_int(hash_reloc_info(self))
}

///|
/// Vmemitcodes.NonSubstReloc.t: relocations that are left untouched by
/// module substitution.
pub(all) enum NonSubstReloc {
  SReloc_Const_sort(Sort)
  SReloc_Const_var(String)
  SReloc_Const_evar(Int32)
  SReloc_Const_b0(Int32)
  SReloc_Const_univ_instance(Instance)
  SReloc_Const_val(Value)
  SReloc_Const_uint(Int64)
  SReloc_Const_float(Double)
  SReloc_Const_string(Bytes)
  SReloc_annot(AnnotSwitch)
  SReloc_caml_prim(CamlPrim)
}

///|
/// Vmemitcodes.NonSubstReloc.to_reloc
pub fn non_subst_reloc_to_reloc(r : NonSubstReloc) -> RelocInfo {
  match r {
    SReloc_Const_sort(s) => Reloc_const(Const_sort(s))
    SReloc_Const_var(id) => Reloc_const(Const_var(id))
    SReloc_Const_evar(e) => Reloc_const(Const_evar(e))
    SReloc_Const_b0(tag) => Reloc_const(Const_b0(tag))
    SReloc_Const_univ_instance(u) => Reloc_const(Const_univ_instance(u))
    SReloc_Const_val(v) => Reloc_const(Const_val(v))
    SReloc_Const_uint(i) => Reloc_const(Const_uint(i))
    SReloc_Const_float(f) => Reloc_const(Const_float(f))
    SReloc_Const_string(s) => Reloc_const(Const_string(s))
    SReloc_annot(annot) => Reloc_annot(annot)
    SReloc_caml_prim(prm) => Reloc_caml_prim(prm)
  }
}

///|
/// Vmemitcodes.Reloc.t
pub(all) enum Reloc {
  SReloc_Const_ind(Inductive)
  SReloc_getglobal(Constant)
  /// index in the non-subst table
  SReloc_indirect(Int32)
}

///|
/// Vmemitcodes.Reloc.to_reloc
pub fn reloc_to_reloc(table : Array[NonSubstReloc], r : Reloc) -> RelocInfo {
  match r {
    SReloc_Const_ind(ind) => Reloc_const(Const_ind(ind))
    SReloc_getglobal(cst) => Reloc_getglobal(cst)
    SReloc_indirect(i) => non_subst_reloc_to_reloc(table[i])
  }
}

///|
/// Vmemitcodes.Reloc.subst
pub fn reloc_subst(s : Substitution, reloc : Reloc) -> Reloc {
  match reloc {
    SReloc_Const_ind(ind) => {
      let ind1 = subst_ind(s, ind)
      if physical_equal(ind1, ind) {
        reloc
      } else {
        SReloc_Const_ind(ind1)
      }
    }
    SReloc_getglobal(cst) => {
      let cst1 = subst_constant(s, cst)
      if physical_equal(cst1, cst) {
        reloc
      } else {
        SReloc_getglobal(cst1)
      }
    }
    SReloc_indirect(_) => reloc
  }
}

///|
/// Vmemitcodes.patches
pub(all) struct Patches {
  reloc_infos : Array[Reloc]
}

///|
/// Vmemitcodes.to_patch
pub(all) struct ToPatch {
  /// the code, one word per element
  tp_code : FixedArray[Int32]
  tp_fv : Array[FvElem]
  /// the positions (word indices) of the relocations, increasing
  tp_pos : Array[Int32]
  tp_reloc : Array[NonSubstReloc]
}

///|
/// Vmemitcodes.patch_int
fn patch_int(tp : ToPatch, reloc : Array[Int32]) -> FixedArray[Int32] {
  let buff = FixedArray::make(tp.tp_code.length(), 0)
  FixedArray::unsafe_blit(buff, 0, tp.tp_code, 0, tp.tp_code.length())
  for pos in tp.tp_pos {
    let id = buff[pos]
    buff[pos] = reloc[id]
  }
  buff
}

///|
/// Vmemitcodes.patch: the code pointer of the code [tp] once each
/// relocation [r] is replaced by [f(r)], and its free variables.
pub fn patch(
  tp_pl : (ToPatch, Patches),
  f : (RelocInfo) -> Int32 raise?,
) -> (Int32, Array[FvElem]) raise? {
  let (tp, pl) = tp_pl
  let reloc = []
  for r in pl.reloc_infos {
    reloc.push(f(reloc_to_reloc(tp.tp_reloc, r)))
  }
  let buff = patch_int(tp, reloc)
  (vm_code_append(buff[:]), tp.tp_fv)
}

// Buffering of bytecode -----------------------------------------------------

///|
/// Vmemitcodes.label_definition
priv enum LabelDefinition {
  Label_defined(Int32)
  Label_undefined(@list.List[(Int32, Int32)])
}

///|
/// Vmemitcodes.env. [out_position] is [out_buffer.length()] (in words).
priv struct EmitEnv {
  out_buffer : Array[Int32]
  mut reloc_pos : @list.List[Int32]
  mut reloc_id : Int32
  /// i-th table element = Label_defined n means that label i was already
  /// encountered and lives at offset n; i-th table element =
  /// Label_undefined l means that the label was not encountered yet, first
  /// integer is the location of the value to be patched in the code, second
  /// one is its origin
  mut label_table : Array[LabelDefinition]
  reloc_info : @hashmap.HashMap[RelocInfo, Int32]
}

///|
/// The maximal size of a code, in words (see the header).
pub let vm_max_code_words : Int32 = 0x3FFFFFFF / 4

///|
/// Vmemitcodes.out_word
fn vm_out_word(env : EmitEnv, w : Int32) -> Unit raise CompileError {
  if env.out_buffer.length() >= vm_max_code_words {
    // Not the right exception...
    too_large_code()
  }
  env.out_buffer.push(w)
}

///|
/// Vmemitcodes.out
fn vm_out(env : EmitEnv, opcode : Int32) -> Unit raise CompileError {
  vm_out_word(env, opcode)
}

///|
/// Vmemitcodes.out_int
fn vm_out_int(env : EmitEnv, n : Int32) -> Unit raise CompileError {
  vm_out_word(env, n)
}

///|
/// Vmemitcodes.is_immed: [Uint63.le (Uint63.of_int i) Uint63.maxuint31].
fn vm_is_immed(i : Int32) -> Bool {
  i >= 0
}

///|
/// Vmemitcodes.is_accu_dead: detect whether the current value of the accu
/// register is no longer needed (i.e., the register is written before
/// being read). If so, the register can be used freely; no need to save
/// and restore it.
fn is_accu_dead(c : @list.List[Instruction]) -> Bool {
  match c {
    Empty => false
    More(c, ..) =>
      match c {
        Kacc(_) | Kenvacc(_) | Kconst(_) | Koffsetclosure(_) | Kgetglobal(_) =>
          true
        _ => false
      }
  }
}

// Handling of local labels and backpatching ------------------------------------

///|
/// Vmemitcodes.extend_label_table
fn extend_label_table(env : EmitEnv, needed : Int32) -> Unit {
  let mut new_size = env.label_table.length()
  while needed >= new_size {
    new_size = 2 * new_size
  }
  let new_table = Array::make(new_size, Label_undefined(@list.List([])))
  for i, d in env.label_table {
    new_table[i] = d
  }
  env.label_table = new_table
}

///|
/// Vmemitcodes.backpatch
fn backpatch(env : EmitEnv, p : (Int32, Int32)) -> Unit {
  let (pos, orig) = p
  let displ = env.out_buffer.length() - orig
  env.out_buffer[pos] = displ
}

///|
/// Vmemitcodes.define_label
fn define_label(env : EmitEnv, lbl : Int32) -> Unit raise Failure {
  if lbl >= env.label_table.length() {
    extend_label_table(env, lbl)
  }
  match env.label_table[lbl] {
    Label_defined(_) => raise Failure("CEmitcode.define_label")
    Label_undefined(patchlist) => {
      patchlist.each(p => backpatch(env, p))
      env.label_table[lbl] = Label_defined(env.out_buffer.length())
    }
  }
}

///|
/// Vmemitcodes.out_label_with_orig
fn out_label_with_orig(
  env : EmitEnv,
  orig : Int32,
  lbl : Int32,
) -> Unit raise CompileError {
  if lbl >= env.label_table.length() {
    extend_label_table(env, lbl)
  }
  match env.label_table[lbl] {
    Label_defined(def) => vm_out_int(env, def - orig)
    Label_undefined(patchlist) => {
      env.label_table[lbl] = Label_undefined(
        patchlist.prepend((env.out_buffer.length(), orig)),
      )
      vm_out_int(env, 0)
    }
  }
}

///|
/// Vmemitcodes.out_label
fn out_label(env : EmitEnv, l : Int32) -> Unit raise CompileError {
  out_label_with_orig(env, env.out_buffer.length(), l)
}

// Relocation information ---------------------------------------------------------

///|
/// Vmemitcodes.enter
fn vm_enter(env : EmitEnv, info : RelocInfo) -> Int32 {
  let pos = env.out_buffer.length()
  env.reloc_pos = env.reloc_pos.prepend(pos)
  match env.reloc_info.get(info) {
    Some(id) => id
    None => {
      let id = env.reloc_id
      env.reloc_id = id + 1
      env.reloc_info.set(info, id)
      id
    }
  }
}

///|
/// Vmemitcodes.slot_for
fn slot_for(env : EmitEnv, r : RelocInfo) -> Unit raise CompileError {
  vm_out_int(env, vm_enter(env, r))
}

///|
/// Vmemitcodes.slot_for_const
fn slot_for_const(
  env : EmitEnv,
  c : StructuredConstant,
) -> Unit raise CompileError {
  slot_for(env, Reloc_const(c))
}

///|
/// Vmemitcodes.slot_for_annot
fn slot_for_annot(env : EmitEnv, a : AnnotSwitch) -> Unit raise CompileError {
  slot_for(env, Reloc_annot(a))
}

///|
/// Vmemitcodes.slot_for_getglobal
fn slot_for_getglobal(env : EmitEnv, p : Constant) -> Unit raise CompileError {
  slot_for(env, Reloc_getglobal(p))
}

///|
/// Vmemitcodes.slot_for_caml_prim
fn slot_for_caml_prim(env : EmitEnv, op : CamlPrim) -> Unit raise CompileError {
  slot_for(env, Reloc_caml_prim(op))
}

// Emission of one instruction ------------------------------------------------------

///|
/// Vmemitcodes.check_prim_op
fn check_prim_op(op : CPrimitive) -> Int32 {
  match op {
    Int63head0 => OP_CHECKHEAD0INT63
    Int63tail0 => OP_CHECKTAIL0INT63
    Int63add => OP_CHECKADDINT63
    Int63sub => OP_CHECKSUBINT63
    Int63mul => OP_CHECKMULINT63
    Int63div => OP_CHECKDIVINT63
    Int63mod => OP_CHECKMODINT63
    Int63divs => OP_CHECKDIVSINT63
    Int63mods => OP_CHECKMODSINT63
    Int63lsr => OP_CHECKLSRINT63
    Int63lsl => OP_CHECKLSLINT63
    Int63asr => OP_CHECKASRINT63
    Int63land => OP_CHECKLANDINT63
    Int63lor => OP_CHECKLORINT63
    Int63lxor => OP_CHECKLXORINT63
    Int63addc => OP_CHECKADDCINT63
    Int63subc => OP_CHECKSUBCINT63
    Int63addCarryC => OP_CHECKADDCARRYCINT63
    Int63subCarryC => OP_CHECKSUBCARRYCINT63
    Int63mulc => OP_CHECKMULCINT63
    Int63diveucl => OP_CHECKDIVEUCLINT63
    Int63div21 => OP_CHECKDIV21INT63
    Int63addMulDiv => OP_CHECKADDMULDIVINT63
    Int63eq => OP_CHECKEQINT63
    Int63lt => OP_CHECKLTINT63
    Int63le => OP_CHECKLEINT63
    Int63lts => OP_CHECKLTSINT63
    Int63les => OP_CHECKLESINT63
    Int63compare => OP_CHECKCOMPAREINT63
    Int63compares => OP_CHECKCOMPARESINT63
    Float64opp => OP_CHECKOPPFLOAT
    Float64abs => OP_CHECKABSFLOAT
    Float64eq => OP_CHECKEQFLOAT
    Float64lt => OP_CHECKLTFLOAT
    Float64le => OP_CHECKLEFLOAT
    Float64compare => OP_CHECKCOMPAREFLOAT
    Float64equal => OP_CHECKEQUALFLOAT
    Float64classify => OP_CHECKCLASSIFYFLOAT
    Float64add => OP_CHECKADDFLOAT
    Float64sub => OP_CHECKSUBFLOAT
    Float64mul => OP_CHECKMULFLOAT
    Float64div => OP_CHECKDIVFLOAT
    Float64sqrt => OP_CHECKSQRTFLOAT
    Float64ofUint63 => OP_CHECKFLOATOFINT63
    Float64normfr_mantissa => OP_CHECKFLOATNORMFRMANTISSA
    Float64frshiftexp => OP_CHECKFRSHIFTEXP
    Float64ldshiftexp => OP_CHECKLDSHIFTEXP
    Float64next_up => OP_CHECKNEXTUPFLOAT
    Float64next_down => OP_CHECKNEXTDOWNFLOAT
    Arraymake
    | Arrayget
    | Arrayset
    | Arraydefault
    | Arraycopy
    | Arraylength
    | Stringmake
    | Stringlength
    | Stringget
    | Stringsub
    | Stringcat
    | Stringcompare => abort("Vmemitcodes.check_prim_op")
  }
}

///|
/// Vmemitcodes.check_caml_prim_op
fn check_caml_prim_op(op : CamlPrim) -> Int32 {
  match op {
    CAML_Arraymake => OP_CHECKCAMLCALL2_1
    CAML_Arrayget => OP_CHECKCAMLCALL2
    CAML_Arrayset => OP_CHECKCAMLCALL3_1
    CAML_Arraydefault | CAML_Arraycopy | CAML_Arraylength => OP_CHECKCAMLCALL1
    CAML_Stringmake => OP_CHECKCAMLCALL2
    CAML_Stringlength => OP_CHECKCAMLCALL1
    CAML_Stringget => OP_CHECKCAMLCALL2
    CAML_Stringsub => OP_CHECKCAMLCALL3
    CAML_Stringcat | CAML_Stringcompare => OP_CHECKCAMLCALL2
  }
}

///|
/// Vmemitcodes.inplace_prim_op
fn inplace_prim_op(op : CPrimitive) -> Bool {
  match op {
    Float64next_up | Float64next_down => true
    _ => false
  }
}

///|
/// Vmemitcodes.check_prim_op_inplace
fn check_prim_op_inplace(op : CPrimitive) -> Int32 {
  match op {
    Float64next_up => OP_CHECKNEXTUPFLOATINPLACE
    Float64next_down => OP_CHECKNEXTDOWNFLOATINPLACE
    _ => abort("Vmemitcodes.check_prim_op_inplace")
  }
}

///|
/// Vmemitcodes.emit_instr
fn emit_instr(env : EmitEnv, i : Instruction) -> Unit raise {
  match i {
    Klabel(lbl) => define_label(env, lbl)
    Kacc(n) =>
      if n < 8 {
        vm_out(env, OP_ACC0 + n)
      } else {
        vm_out(env, OP_ACC)
        vm_out_int(env, n)
      }
    Kenvacc(n) =>
      if n >= 0 && n <= 3 {
        vm_out(env, OP_ENVACC0 + n)
      } else {
        vm_out(env, OP_ENVACC)
        vm_out_int(env, n)
      }
    Koffsetclosure(ofs) =>
      if ofs == 0 || ofs == 1 {
        vm_out(env, OP_OFFSETCLOSURE0 + ofs)
      } else {
        vm_out(env, OP_OFFSETCLOSURE)
        vm_out_int(env, ofs)
      }
    Kpush => vm_out(env, OP_PUSH)
    Kpop(n) => {
      vm_out(env, OP_POP)
      vm_out_int(env, n)
    }
    Kpush_retaddr(lbl) => {
      vm_out(env, OP_PUSH_RETADDR)
      out_label(env, lbl)
    }
    Kshort_apply(n) => {
      guard 1 <= n && n <= 4 else { abort("Vmemitcodes.emit_instr") }
      vm_out(env, OP_APPLY1 + n - 1)
    }
    Kapply(n) => {
      vm_out(env, OP_APPLY)
      vm_out_int(env, n)
    }
    Kappterm(n, sz) =>
      if n < 4 {
        vm_out(env, OP_APPTERM1 + n - 1)
        vm_out_int(env, sz)
      } else {
        vm_out(env, OP_APPTERM)
        vm_out_int(env, n)
        vm_out_int(env, sz)
      }
    Kreturn(n) => {
      vm_out(env, OP_RETURN)
      vm_out_int(env, n)
    }
    Kjump => {
      vm_out(env, OP_RETURN)
      vm_out_int(env, 0)
    }
    Krestart => vm_out(env, OP_RESTART)
    Kgrab(n) => {
      vm_out(env, OP_GRAB)
      vm_out_int(env, n)
    }
    Kgrabrec(rec_arg) => {
      vm_out(env, OP_GRABREC)
      vm_out_int(env, rec_arg)
    }
    Kclosure(lbl, n) => {
      vm_out(env, OP_CLOSURE)
      vm_out_int(env, n)
      out_label(env, lbl)
    }
    Kclosurerec(nfv, init, lbl_types, lbl_bodies) => {
      vm_out(env, OP_CLOSUREREC)
      vm_out_int(env, lbl_bodies.length())
      vm_out_int(env, nfv)
      vm_out_int(env, init)
      let org = env.out_buffer.length()
      for l in lbl_types {
        out_label_with_orig(env, org, l)
      }
      let org = env.out_buffer.length()
      for l in lbl_bodies {
        out_label_with_orig(env, org, l)
      }
    }
    Kclosurecofix(nfv, init, lbl_types, lbl_bodies) => {
      vm_out(env, OP_CLOSURECOFIX)
      vm_out_int(env, lbl_bodies.length())
      vm_out_int(env, nfv)
      vm_out_int(env, init)
      let org = env.out_buffer.length()
      for l in lbl_types {
        out_label_with_orig(env, org, l)
      }
      let org = env.out_buffer.length()
      for l in lbl_bodies {
        out_label_with_orig(env, org, l)
      }
    }
    Kgetglobal(q) => {
      vm_out(env, OP_GETGLOBAL)
      slot_for_getglobal(env, q)
    }
    Ksubstinstance(u) => {
      vm_out(env, OP_SUBSTINSTANCE)
      slot_for_const(env, Const_univ_instance(u))
    }
    Kconst(Const_b0(i)) if vm_is_immed(i) =>
      if i >= 0 && i <= 3 {
        vm_out(env, OP_CONST0 + i)
      } else {
        vm_out(env, OP_CONSTINT)
        vm_out_int(env, i)
      }
    Kconst(c) => {
      vm_out(env, OP_GETGLOBAL)
      slot_for_const(env, c)
    }
    Kmakeblock(n, t) =>
      if 0 < n && n < 4 {
        vm_out(env, OP_MAKEBLOCK1 + n - 1)
        vm_out_int(env, t)
      } else {
        vm_out(env, OP_MAKEBLOCK)
        vm_out_int(env, n)
        vm_out_int(env, t)
      }
    Kmakeswitchblock(typlbl, swlbl, annot, sz) => {
      vm_out(env, OP_MAKESWITCHBLOCK)
      out_label(env, typlbl)
      out_label(env, swlbl)
      slot_for_annot(env, annot)
      vm_out_int(env, sz)
    }
    Kswitch(tbl_const, tbl_block) => {
      let lenb = tbl_block.length()
      let lenc = tbl_const.length()
      guard lenb < 0x100 && lenc < 0x1000000 else {
        abort("Vmemitcodes.emit_instr: switch")
      }
      vm_out(env, OP_SWITCH)
      // out_word env lenb lenc (lenc asr 8) (lenc asr 16)
      vm_out_word(env, lenb | (lenc << 8))
      let org = env.out_buffer.length()
      for l in tbl_const {
        out_label_with_orig(env, org, l)
      }
      for l in tbl_block {
        out_label_with_orig(env, org, l)
      }
    }
    Kpushfields(n) => {
      vm_out(env, OP_PUSHFIELDS)
      vm_out_int(env, n)
    }
    Kfield(n) =>
      if n <= 1 {
        vm_out(env, OP_GETFIELD0 + n)
      } else {
        vm_out(env, OP_GETFIELD)
        vm_out_int(env, n)
      }
    Ksetfield(n) => {
      vm_out(env, OP_SETFIELD)
      vm_out_int(env, n)
    }
    Ksequence(_) => raise @clib.InvalidArgument("Vmemitcodes.emit_instr")
    Kproj(p) => {
      vm_out(env, OP_PROJ)
      vm_out_int(env, p)
    }
    Kensurestackcapacity(size) => {
      vm_out(env, OP_ENSURESTACKCAPACITY)
      vm_out_int(env, size)
    }
    Kbranch(lbl) => {
      vm_out(env, OP_BRANCH)
      out_label(env, lbl)
    }
    Kprim(op, (q, _u)) => {
      vm_out(env, check_prim_op(op))
      slot_for_getglobal(env, q)
    }
    Kcamlprim(op, lbl) => {
      vm_out(env, check_caml_prim_op(op))
      out_label(env, lbl)
      slot_for_caml_prim(env, op)
    }
    Kstop => vm_out(env, OP_STOP)
  }
}

///|
/// Vmemitcodes.emit: emission of a current list and remaining lists of
/// instructions. Include some peephole optimization. (Upstream's tail
/// recursion is a loop.)
fn vm_emit(
  env : EmitEnv,
  insns : @list.List[Instruction],
  remaining : @list.List[@list.List[Instruction]],
) -> Unit raise {
  let mut insns = insns
  let mut remaining = remaining
  while true {
    match insns {
      Empty =>
        match remaining {
          Empty => return
          More(first, tail=rest) => {
            insns = first
            remaining = rest
          }
        }
      // Peephole optimizations
      More(Kpush, tail=More(Kacc(n), tail=c)) => {
        let mut nb = 1
        let mut c1 = c
        while c1 is More(Kpush, tail=More(Kacc(j), tail=c2)) && j == n {
          nb += 1
          c1 = c2
        }
        if nb >= 3 || (nb >= 2 && n > 7) {
          vm_out(env, OP_PUSHACCMANY)
          vm_out_int(env, n)
          vm_out_int(env, nb)
          insns = c1
        } else {
          if n == 0 {
            vm_out(env, OP_PUSH)
          } else if n < 8 {
            vm_out(env, OP_PUSHACC1 + n - 1)
          } else {
            vm_out(env, OP_PUSHACC)
            vm_out_int(env, n)
          }
          insns = c
        }
      }
      More(Kpush, tail=More(Kenvacc(n), tail=c)) => {
        let mut nb = 1
        let mut c1 = c
        while c1 is More(Kpush, tail=More(Kenvacc(j), tail=c2)) && j == n - nb {
          nb += 1
          c1 = c2
        }
        if nb >= 3 || (nb >= 2 && n > 3) {
          vm_out(env, OP_PUSHENVACCMANY)
          vm_out_int(env, n - nb + 1)
          vm_out_int(env, nb)
          insns = c1
        } else {
          if n >= 0 && n <= 3 {
            vm_out(env, OP_PUSHENVACC0 + n)
          } else {
            vm_out(env, OP_PUSHENVACC)
            vm_out_int(env, n)
          }
          insns = c
        }
      }
      More(Kpush, tail=More(Koffsetclosure(ofs), tail=c)) => {
        if ofs == 0 || ofs == 1 {
          vm_out(env, OP_PUSHOFFSETCLOSURE0 + ofs)
        } else {
          vm_out(env, OP_PUSHOFFSETCLOSURE)
          vm_out_int(env, ofs)
        }
        insns = c
      }
      More(Kpush, tail=More(Kgetglobal(id), tail=c)) => {
        vm_out(env, OP_PUSHGETGLOBAL)
        slot_for_getglobal(env, id)
        insns = c
      }
      More(Kpush, tail=More(Kconst(Const_b0(i)), tail=c)) if vm_is_immed(i) => {
        if i >= 0 && i <= 3 {
          vm_out(env, OP_PUSHCONST0 + i)
        } else {
          vm_out(env, OP_PUSHCONSTINT)
          vm_out_int(env, i)
        }
        insns = c
      }
      More(Kpush, tail=More(Kconst(const_), tail=c)) => {
        vm_out(env, OP_PUSHGETGLOBAL)
        slot_for_const(env, const_)
        insns = c
      }
      More(Kpushfields(1), tail=c) if is_accu_dead(c) => {
        vm_out(env, OP_GETFIELD0)
        insns = c.prepend(Kpush)
      }
      More(Kpop(n), tail=More(Kjump, tail=c)) => {
        vm_out(env, OP_RETURN)
        vm_out_int(env, n)
        insns = c
      }
      More(Ksequence(c1), tail=c) => {
        insns = c1
        remaining = remaining.prepend(c)
      }
      More(Kprim(op1, (q1, _)), tail=More(Kprim(op2, (q2, _)), tail=c)) if inplace_prim_op(
          op2,
        ) => {
        vm_out(env, check_prim_op(op1))
        slot_for_getglobal(env, q1)
        vm_out(env, check_prim_op_inplace(op2))
        slot_for_getglobal(env, q2)
        insns = c
      }
      // Default case
      More(instr, tail=c) => {
        emit_instr(env, instr)
        insns = c
      }
    }
  }
}

// Substitution ---------------------------------------------------------------------

///|
/// Vmemitcodes.subst_patches
fn subst_patches(subst : Substitution, p : Patches) -> Patches {
  let infos = @clib.CArray::smart_map(r => reloc_subst(subst, r), p.reloc_infos)
  { reloc_infos: infos, }
}

///|
/// Vmemitcodes.pbody_code
pub(all) enum PBodyCode[A] {
  BCdefined(Array[Bool], A, Patches)
  BCalias(Constant)
  BCconstant
  BCuncompiled
}

///|
/// Vmemitcodes.body_code
pub type BodyCode = PBodyCode[ToPatch]

///|
/// Vmemitcodes.subst_body_code
pub fn[A] subst_body_code(s : Substitution, bc : PBodyCode[A]) -> PBodyCode[A] {
  match bc {
    BCdefined(m, x, tp) => BCdefined(m, x, subst_patches(s, tp))
    BCalias(cu) => BCalias(subst_constant(s, cu))
    BCconstant => BCconstant
    BCuncompiled => BCuncompiled
  }
}

///|
/// Vmemitcodes.to_memory: the code of the instructions [code] (whose free
/// variables are [fv]) and its relocations.
pub fn to_memory(
  fv : Array[FvElem],
  code : @list.List[Instruction],
) -> (ToPatch, Patches) raise {
  let env : EmitEnv = {
    out_buffer: Array(capacity=256),
    reloc_id: 0,
    reloc_pos: @list.List([]),
    label_table: Array::make(16, Label_undefined(@list.List([]))),
    reloc_info: @hashmap.HashMap([], capacity=91),
  }
  vm_emit(env, code, @list.List([]))
  let code = FixedArray::make(env.out_buffer.length(), 0)
  for i, w in env.out_buffer {
    code[i] = w
  }
  // the relocations sorted by identifier
  let reloc : Array[RelocInfo?] = Array::make(env.reloc_id, None)
  for r, id in env.reloc_info {
    reloc[id] = Some(r)
  }
  let table : Array[NonSubstReloc] = []
  let push = (r : NonSubstReloc) => {
    let id = table.length()
    table.push(r)
    SReloc_indirect(id)
  }
  let reloc_infos = reloc.map(r => {
    match r {
      None => abort("Vmemitcodes.to_memory")
      Some(Reloc_getglobal(cst)) => SReloc_getglobal(cst)
      Some(Reloc_const(Const_ind(ind))) => SReloc_Const_ind(ind)
      Some(Reloc_annot(annot)) => push(SReloc_annot(annot))
      Some(Reloc_caml_prim(prm)) => push(SReloc_caml_prim(prm))
      Some(Reloc_const(Const_sort(s))) => push(SReloc_Const_sort(s))
      Some(Reloc_const(Const_var(id))) => push(SReloc_Const_var(id))
      Some(Reloc_const(Const_evar(e))) => push(SReloc_Const_evar(e))
      Some(Reloc_const(Const_b0(tag))) => push(SReloc_Const_b0(tag))
      Some(Reloc_const(Const_univ_instance(u))) =>
        push(SReloc_Const_univ_instance(u))
      Some(Reloc_const(Const_val(v))) => push(SReloc_Const_val(v))
      Some(Reloc_const(Const_uint(i))) => push(SReloc_Const_uint(i))
      Some(Reloc_const(Const_float(f))) => push(SReloc_Const_float(f))
      Some(Reloc_const(Const_string(s))) => push(SReloc_Const_string(s))
    }
  })
  let positions = env.reloc_pos.rev().to_array()
  let reloc = { reloc_infos, }
  let to_patch = {
    tp_code: code,
    tp_fv: fv,
    tp_pos: positions,
    tp_reloc: table,
  }
  for lbl in env.label_table {
    match lbl {
      Label_defined(_) => ()
      Label_undefined(patchlist) =>
        if !patchlist.is_empty() {
          abort("Vmemitcodes.to_memory: undefined label")
        }
    }
  }
  (to_patch, reloc)
}
