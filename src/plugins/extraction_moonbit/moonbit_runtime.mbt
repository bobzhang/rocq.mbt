// Not in upstream: the runtime support of the code extracted to MoonBit,
// emitted at the end of a monolithic extraction (the parts it uses) or
// in rocq_runtime.mbt for a modular one.

///|
let mb_runtime_lazy : String =
  #|
  #|// Runtime: memoized lazy values (coinductive types).
  #|pub struct RocqLazy[T] {
  #|  mut thunk : (() -> T)?
  #|  mut value : T?
  #|  // for the universal version of a typed lazy value: gives back the
  #|  // typed one (see rocq_lazy_of_obj_back)
  #|  mut back : (() -> Unit)?
  #|}
  #|
  #|pub fn[T] RocqLazy::make(f : () -> T) -> RocqLazy[T] {
  #|  { thunk: Some(f), value: None, back: None }
  #|}
  #|
  #|pub fn[T] RocqLazy::set_back(self : RocqLazy[T], back : () -> Unit) -> Unit {
  #|  self.back = Some(back)
  #|}
  #|
  #|pub fn[T] RocqLazy::force(self : RocqLazy[T]) -> T {
  #|  match self.value {
  #|    Some(v) => v
  #|    None =>
  #|      match self.thunk {
  #|        Some(f) => {
  #|          self.thunk = None
  #|          let v = f()
  #|          self.value = Some(v)
  #|          v
  #|        }
  #|        None => abort("rocq: lazy value forced during its own computation")
  #|      }
  #|  }
  #|}
  #|

///|
let mb_runtime_parray : String =
  #|
  #|// Runtime: persistent arrays (PArray), copy on write, with a default value.
  #|pub struct RocqPArray[T] {
  #|  data : Array[T]
  #|  default : T
  #|}
  #|
  #|pub let rocq_parray_max_length : Int64 = 4194303L
  #|
  #|pub fn[T] rocq_parray_of_array(data : Array[T], default : T) -> RocqPArray[T] {
  #|  { data, default }
  #|}
  #|
  #|pub fn[T] rocq_parray_make(n : Int64, d : T) -> RocqPArray[T] {
  #|  let n = if n > rocq_parray_max_length || n < 0L { rocq_parray_max_length } else { n }
  #|  { data: Array::make(n.to_int(), d), default: d }
  #|}
  #|
  #|pub fn[T] rocq_parray_get(a : RocqPArray[T], i : Int64) -> T {
  #|  if i >= 0L && i < a.data.length().to_int64() { a.data[i.to_int()] } else { a.default }
  #|}
  #|
  #|pub fn[T] rocq_parray_set(a : RocqPArray[T], i : Int64, v : T) -> RocqPArray[T] {
  #|  if i >= 0L && i < a.data.length().to_int64() {
  #|    let data = a.data.copy()
  #|    data[i.to_int()] = v
  #|    { data, default: a.default }
  #|  } else {
  #|    a
  #|  }
  #|}
  #|
  #|pub fn[T] rocq_parray_length(a : RocqPArray[T]) -> Int64 {
  #|  a.data.length().to_int64()
  #|}
  #|
  #|pub fn[T] rocq_parray_default(a : RocqPArray[T]) -> T {
  #|  a.default
  #|}
  #|
  #|pub fn[T] rocq_parray_copy(a : RocqPArray[T]) -> RocqPArray[T] {
  #|  { data: a.data.copy(), default: a.default }
  #|}
  #|

///|
let mb_runtime_obj : String =
  #|
  #|// Runtime: the universal representation of values.
  #|pub(all) enum RocqObj {
  #|  Con(Int, Array[RocqObj])
  #|  Fun((RocqObj) -> RocqObj)
  #|  Lz(RocqLazy[RocqObj])
  #|  Tup(Array[RocqObj])
  #|  U
  #|  B(Bool)
  #|  I(Int)
  #|  L(Int64)
  #|  D(Double)
  #|  Z(BigInt)
  #|  S(String)
  #|  C(Char)
  #|  By(Bytes)
  #|  Opt(RocqObj?)
  #|  PA(RocqPArray[RocqObj])
  #|  Foreign(() -> Unit)
  #|}
  #|
  #|pub fn rocq_app(f : RocqObj, x : RocqObj) -> RocqObj {
  #|  match f {
  #|    Fun(g) => g(x)
  #|    U => U
  #|    _ => abort("rocq: application of a non-function")
  #|  }
  #|}
  #|
  #|pub fn rocq_force(o : RocqObj) -> RocqObj {
  #|  match o {
  #|    Lz(l) => l.force()
  #|    _ => o
  #|  }
  #|}
  #|
  #|pub fn rocq_of_obj_B(o : RocqObj) -> Bool {
  #|  match o { B(x) => x; _ => abort("rocq: Bool expected") }
  #|}
  #|
  #|pub fn rocq_of_obj_I(o : RocqObj) -> Int {
  #|  match o { I(x) => x; _ => abort("rocq: Int expected") }
  #|}
  #|
  #|pub fn rocq_of_obj_L(o : RocqObj) -> Int64 {
  #|  match o { L(x) => x; _ => abort("rocq: Int64 expected") }
  #|}
  #|
  #|pub fn rocq_of_obj_D(o : RocqObj) -> Double {
  #|  match o { D(x) => x; _ => abort("rocq: Double expected") }
  #|}
  #|
  #|pub fn rocq_of_obj_Z(o : RocqObj) -> BigInt {
  #|  match o { Z(x) => x; _ => abort("rocq: BigInt expected") }
  #|}
  #|
  #|pub fn rocq_of_obj_S(o : RocqObj) -> String {
  #|  match o { S(x) => x; _ => abort("rocq: String expected") }
  #|}
  #|
  #|pub fn rocq_of_obj_C(o : RocqObj) -> Char {
  #|  match o { C(x) => x; _ => abort("rocq: Char expected") }
  #|}
  #|
  #|pub fn rocq_of_obj_By(o : RocqObj) -> Bytes {
  #|  match o { By(x) => x; _ => abort("rocq: Bytes expected") }
  #|}
  #|
  #|pub fn rocq_of_obj_Opt(o : RocqObj) -> RocqObj? {
  #|  match o { Opt(x) => x; _ => abort("rocq: Option expected") }
  #|}
  #|
  #|pub fn rocq_of_obj_PA(o : RocqObj) -> RocqPArray[RocqObj] {
  #|  match o { PA(x) => x; _ => abort("rocq: PArray expected") }
  #|}
  #|
  #|pub fn rocq_of_obj_Tup(o : RocqObj) -> Array[RocqObj] {
  #|  match o { Tup(x) => x; _ => abort("rocq: tuple expected") }
  #|}
  #|
  #|pub fn[T] rocq_parray_to_obj(a : RocqPArray[T], f : (T) -> RocqObj) -> RocqObj {
  #|  PA({ data: a.data.map(f), default: f(a.default) })
  #|}
  #|
  #|pub fn[T] rocq_parray_of_obj(o : RocqObj, f : (RocqObj) -> T) -> RocqPArray[T] {
  #|  match o {
  #|    PA(a) => { data: a.data.map(f), default: f(a.default) }
  #|    _ => abort("rocq: PArray expected")
  #|  }
  #|}
  #|
  #|// The typed lazy value whose universal version is [o], if [o] is one
  #|// (its [back] puts it in [cell]): converting a lazy value back and forth
  #|// gives the value itself, instead of a new layer of conversion.
  #|pub fn[T] rocq_lazy_of_obj_back(cell : RocqForeignCell[RocqLazy[T]], o : RocqObj) -> RocqLazy[T]? {
  #|  match o {
  #|    Lz(u) =>
  #|      match u.back {
  #|        Some(put) => {
  #|          cell.v = None
  #|          put()
  #|          let r = cell.v
  #|          cell.v = None
  #|          r
  #|        }
  #|        None => None
  #|      }
  #|    _ => None
  #|  }
  #|}
  #|
  #|// A value of a custom type without a representation of its own: a
  #|// closure that puts it in the cell of its type (one cell per type).
  #|pub(all) struct RocqForeignCell[T] {
  #|  mut v : T?
  #|}
  #|
  #|pub fn[T] rocq_foreign_to_obj(cell : RocqForeignCell[T], x : T) -> RocqObj {
  #|  Foreign(fn() { cell.v = Some(x) })
  #|}
  #|
  #|pub fn[T] rocq_foreign_of_obj(cell : RocqForeignCell[T], o : RocqObj) -> T {
  #|  match o {
  #|    Foreign(put) => {
  #|      cell.v = None
  #|      put()
  #|      match cell.v {
  #|        Some(x) => { cell.v = None; x }
  #|        None => abort("rocq: value of another custom type")
  #|      }
  #|    }
  #|    _ => abort("rocq: value of a custom type expected")
  #|  }
  #|}
  #|

///|
/// The runtime parts.
fn mb_runtime(lazy_ : Bool, obj : Bool, parray : Bool) -> String {
  (if lazy_ { mb_runtime_lazy } else { "" }) +
  (if parray { mb_runtime_parray } else { "" }) +
  (if obj { mb_runtime_obj } else { "" })
}
