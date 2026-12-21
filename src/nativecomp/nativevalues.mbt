// The host side of kernel/nativevalues.ml: reading back the values computed
// by a module.
//
// Values live in the WebAssembly instance; the host refers to them by
// handles (indices in a table of the instance, see runtime.wat), and the
// accessors of Nativevalues (kind_of_value, atom_of_accu, block_field, ...)
// are calls of the instance's exports. Universe instances and sorts are
// computed by the host from the description the code builds.

///|
/// A query: the values are read by the exports of the runtime module.
pub struct NQuery {
  runner : NativeRunner
  inst : Int32
  /// [session_generation] when the query was made: the handles are lost
  /// when the session is reset (e.g. the worker process died)
  gen : Int32
}

///|
/// The query of the results of the module instance [_inst] (the values of
/// all the modules live in the handle table of the runtime module).
pub fn NQuery::NQuery(_inst : Int32) -> NQuery raise NativeError {
  {
    runner: get_runner(),
    inst: runtime_instance(),
    gen: session_generation.val,
  }
}

///|
fn NQuery::call(
  self : NQuery,
  f : String,
  args : Array[Int64],
) -> Int64 raise NativeError {
  guard self.gen == session_generation.val else {
    raise NativeError("The values of the native computation were lost.")
  }
  (self.runner.call)(self.inst, f, args)
}

///|
fn NQuery::calli(
  self : NQuery,
  f : String,
  args : Array[Int32],
) -> Int32 raise NativeError {
  self.call(f, args.map(Int32::to_int64)).to_int()
}

///|
/// A value of the instance.
pub type NVal = Int32

///|
/// Nativevalues.kind (Values.kind)
pub(all) enum ValueKind {
  Vaccu(NVal)
  Vfun(NVal)
  Vprod(@kernel.Name, NVal, NVal)
  Vconst(Int32)
  Vblock(NVal)
  Vint64(Int64)
  Vfloat64(Double)
  Vstring(Bytes)
  Varray(NVal)
}

///|
/// Nativevalues.atom
pub(all) enum Atom {
  Arel(Int32)
  Aconstant(@kernel.Constant, @kernel.Instance)
  Aind(@kernel.Inductive, @kernel.Instance)
  Asort(@kernel.Sort)
  Avar(String)
  /// annotation, accumulator, predicate, branches
  Acase(AnnotSw, NVal, NVal, NVal)
  /// types, bodies, rec_pos, pos
  Afix(Array[NVal], Array[NVal], Array[Int32], Int32)
  /// types, bodies, pos, arguments
  Acofix(Array[NVal], Array[NVal], Int32, Array[NVal])
  Aevar(Int32, Array[NVal])
  Aproj(@kernel.Inductive, Int32, NVal)
}

///|
/// The current number of handles (to release the handles allocated after).
pub fn NQuery::mark(self : NQuery) -> Int32 raise NativeError {
  self.calli("rt_mark", [])
}

///|
pub fn NQuery::release(self : NQuery, mark : Int32) -> Unit raise NativeError {
  // nothing to release in a new session
  if self.gen == session_generation.val {
    ignore(self.calli("rt_release", [mark]))
  }
}

///|
/// The value set by [MLsetref rt<i+1>].
pub fn NQuery::result(self : NQuery, i : Int32) -> NVal raise NativeError {
  self.calli("rt_result", [i])
}

///|
pub fn NQuery::phys_equal(
  self : NQuery,
  v1 : NVal,
  v2 : NVal,
) -> Bool raise NativeError {
  v1 == v2 || self.calli("rt_eq", [v1, v2]) != 0
}

///|
fn name_of_symbol(i : Int32) -> @kernel.Name {
  match get_symbol(i) {
    SymbName(n) => n
    _ => abort("Nativevalues: get_name failed")
  }
}

///|
/// Nativevalues.kind_of_value
pub fn NQuery::kind_of_value(
  self : NQuery,
  v : NVal,
) -> ValueKind raise NativeError {
  match self.calli("rt_kind", [v]) {
    0 => Vaccu(v)
    1 => Vfun(v)
    2 =>
      Vprod(
        name_of_symbol(self.calli("rt_prod_name", [v])),
        self.calli("rt_prod_dom", [v]),
        self.calli("rt_prod_codom", [v]),
      )
    3 => Vconst(self.calli("rt_const", [v]))
    4 => Vblock(v)
    5 => Vint64(self.call("rt_int", [v.to_int64()]))
    6 => Vfloat64(self.call("rt_float", [v.to_int64()]).reinterpret_as_double())
    7 => {
      let len = self.calli("rt_string_length", [v])
      let b = FixedArray::make(len, b'\x00')
      let mut i = 0
      while i < len {
        let w = self.call("rt_string_word", [v.to_int64(), i.to_int64()])
        for j in 0..<8 {
          if i + j < len {
            b[i + j] = ((w >> (8 * j)) & 0xffL).to_byte()
          }
        }
        i += 8
      }
      Vstring(Bytes::from_array(b))
    }
    8 => Varray(v)
    k => raise NativeError("Nativevalues.kind_of_value: kind \{k}")
  }
}

///|
pub fn NQuery::block_tag(self : NQuery, b : NVal) -> Int32 raise NativeError {
  self.calli("rt_block_tag", [b])
}

///|
pub fn NQuery::block_size(self : NQuery, b : NVal) -> Int32 raise NativeError {
  self.calli("rt_block_size", [b])
}

///|
pub fn NQuery::block_field(
  self : NQuery,
  b : NVal,
  i : Int32,
) -> NVal raise NativeError {
  self.calli("rt_block_field", [b, i])
}

///|
/// [apply f x]
pub fn NQuery::apply(
  self : NQuery,
  f : NVal,
  x : NVal,
) -> NVal raise NativeError {
  self.calli("rt_apply", [f, x])
}

///|
/// Nativevalues.napply
pub fn NQuery::napply(
  self : NQuery,
  f : NVal,
  args : Array[NVal],
) -> NVal raise NativeError {
  let mut f = f
  for a in args {
    f = self.apply(f, a)
  }
  f
}

///|
/// Nativevalues.mk_rel_accu
pub fn NQuery::mk_rel_accu(self : NQuery, i : Int32) -> NVal raise NativeError {
  self.calli("rt_mk_rel_accu", [i])
}

///|
/// Nativevalues.mk_rels_accu
pub fn NQuery::mk_rels_accu(
  self : NQuery,
  lvl : Int32,
  len : Int32,
) -> Array[NVal] raise NativeError {
  let r = []
  for i in 0..<len {
    r.push(self.mk_rel_accu(lvl + i))
  }
  r
}

///|
/// Nativevalues.mk_const
pub fn NQuery::mk_const(self : NQuery, tag : Int32) -> NVal raise NativeError {
  self.calli("rt_mk_const", [tag])
}

///|
/// Nativevalues.mk_block: the fields must be consecutive handles (as
/// returned by [mk_rels_accu]).
pub fn NQuery::mk_block(
  self : NQuery,
  tag : Int32,
  args : Array[NVal],
) -> NVal raise NativeError {
  if args.is_empty() {
    return self.mk_const(tag)
  }
  for i in 1..<args.length() {
    guard args[i] == args[0] + i else {
      raise NativeError("Nativevalues.mk_block: fields")
    }
  }
  self.calli("rt_mk_block", [tag, args[0], args.length()])
}

///|
/// Nativevalues.accu_nargs
pub fn NQuery::accu_nargs(self : NQuery, k : NVal) -> Int32 raise NativeError {
  self.calli("rt_accu_nargs", [k])
}

///|
/// Nativevalues.args_of_accu, in application order (upstream: the reverse).
pub fn NQuery::accu_args(
  self : NQuery,
  k : NVal,
) -> Array[NVal] raise NativeError {
  let n = self.accu_nargs(k)
  if n == 0 {
    return []
  }
  let base = self.calli("rt_accu_args", [k, n])
  Array::makei(n, i => base + i)
}

///|
fn NQuery::arr(self : NQuery, a : NVal) -> Array[NVal] raise NativeError {
  let n = self.calli("rt_arr_length", [a])
  let r = []
  for i in 0..<n {
    r.push(self.calli("rt_arr_get", [a, i]))
  }
  r
}

///|
/// The universe instance (or sort) described by [v].
fn NQuery::univ(self : NQuery, v : NVal) -> UnivVal raise NativeError {
  match self.calli("rt_univ_kind", [v]) {
    0 =>
      match get_symbol(self.calli("rt_univ_sym", [v])) {
        SymbInstance(u) => UInst(u)
        _ => abort("Nativevalues: get_instance failed")
      }
    1 =>
      match
        (
          self.univ(self.calli("rt_univ_a", [v])),
          self.univ(self.calli("rt_univ_b", [v])),
        ) {
        (UInst(u), UInst(i)) => UInst(@kernel.subst_instance_instance(u, i))
        _ => abort("Nativevalues: subst_instance_instance")
      }
    2 => UInst(@kernel.empty_instance)
    3 =>
      match get_symbol(self.calli("rt_univ_sym", [v])) {
        SymbSort(s) => USort(s)
        _ => abort("Nativevalues: get_sort failed")
      }
    4 =>
      match
        (
          self.univ(self.calli("rt_univ_a", [v])),
          self.univ(self.calli("rt_univ_b", [v])),
        ) {
        (UInst(u), USort(s)) => USort(@kernel.subst_instance_sort(u, s))
        _ => abort("Nativevalues: subst_instance_sort")
      }
    k => raise NativeError("Nativevalues: universe kind \{k}")
  }
}

///|
priv enum UnivVal {
  UInst(@kernel.Instance)
  USort(@kernel.Sort)
}

///|
fn NQuery::instance(
  self : NQuery,
  v : NVal,
) -> @kernel.Instance raise NativeError {
  match self.univ(v) {
    UInst(u) => u
    USort(_) => abort("Nativevalues: instance expected")
  }
}

///|
/// Nativevalues.atom_of_accu
pub fn NQuery::atom_of_accu(self : NQuery, k : NVal) -> Atom raise NativeError {
  let a = self.calli("rt_accu_atom", [k])
  let int = (i : Int32) => self.calli("rt_atom_int", [a, i])
  let val = (i : Int32) => self.calli("rt_atom_val", [a, i])
  match self.calli("rt_atom_kind", [a]) {
    0 => Arel(int(0))
    1 =>
      match get_symbol(int(0)) {
        SymbConst(c) => Aconstant(c, self.instance(val(0)))
        _ => abort("Nativevalues: get_const failed")
      }
    2 =>
      match get_symbol(int(0)) {
        SymbInd(ind) => Aind(ind, self.instance(val(0)))
        _ => abort("Nativevalues: get_ind failed")
      }
    3 =>
      match self.univ(val(0)) {
        USort(s) => Asort(s)
        UInst(_) => abort("Nativevalues: sort expected")
      }
    4 =>
      match name_of_symbol(int(0)) {
        Name(id) => Avar(id)
        Anonymous => abort("Nativevalues: Avar")
      }
    5 =>
      match get_symbol(int(0)) {
        SymbMatch(sw) => Acase(sw, val(0), val(1), val(2))
        _ => abort("Nativevalues: get_match failed")
      }
    6 => {
      let rp = match get_symbol(int(0)) {
        SymbRecPos(rp) => rp
        _ => abort("Nativevalues: rec_pos")
      }
      Afix(self.arr(val(0)), self.arr(val(1)), rp, int(1))
    }
    7 => Acofix(self.arr(val(0)), self.arr(val(1)), int(0), self.arr(val(2)))
    8 =>
      match get_symbol(int(0)) {
        SymbEvar(e) => Aevar(e, self.arr(val(0)))
        _ => abort("Nativevalues: get_evar failed")
      }
    9 =>
      match get_symbol(int(0)) {
        SymbProj(ind, k) => Aproj(ind, k, val(0))
        _ => abort("Nativevalues: get_proj failed")
      }
    k => raise NativeError("Nativevalues: atom kind \{k}")
  }
}

///|
/// Parray.length_int of a persistent array value.
pub fn NQuery::parray_length(
  self : NQuery,
  t : NVal,
) -> Int32 raise NativeError {
  self.calli("rt_parray_length", [t])
}

///|
pub fn NQuery::parray_get(
  self : NQuery,
  t : NVal,
  i : Int32,
) -> NVal raise NativeError {
  self.calli("rt_parray_get", [t, i])
}

///|
pub fn NQuery::parray_default(
  self : NQuery,
  t : NVal,
) -> NVal raise NativeError {
  self.calli("rt_parray_default", [t])
}
