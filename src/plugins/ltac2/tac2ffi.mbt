// Port of plugins/ltac2/tac2ffi.ml: conversions between OCaml (here
// MoonBit) and Ltac2 values.
//
// Deviations:
// * ['a repr] is [FfiRepr[A]] ([Repr] is the type of the derived [Debug] printers), a record of the two conversions; the [to_*]
//   functions abort on a value of unexpected shape (OCaml: [assert false]),
//   so they do not raise.
// * [exception LtacError of KerName.t * valexpr array] is the suberror
//   [LtacError]. An error may be located ([@lib.LocatedError], see
//   PORTING.md): [of_exn] looks through the location (OCaml ignores the
//   info of an Ltac2 exception too).
// * [Exninfo.iexn] is [IExn = (Error, ExnInfo)] and [Exninfo.info] is
//   [ExnInfo] (tac2bt.mbt).
// * Types of the lower layers: [Evar.t] is [Int], [Constant.t] a [KerPair],
//   [Uint63.t] an [Int64], [Float64.t] a [Double], [Pstring.t] [Bytes],
//   [Nameops.Fresh.t] [@engine.Fresh], [Conv_oracle.level]
//   [@kernel.OracleLevel], [binder] is [(BinderAnnot, Constr)] (the
//   kernel's binder annotations are not generic); [EConstr.ESorts.t] is
//   [@kernel.Sort] and [EConstr.EInstance.t] [@kernel.Instance] (EConstr
//   shares the kernel's terms).
// * Ltac2 strings ([Bytes.t]) are [FixedArray[Byte]]; [of_string] /
//   [to_string] convert from / to the UTF-8 bytes of a MoonBit [String],
//   [of_char] / [to_char] use [Byte].
// * [ModField.t] is [ModField] ([Ref] is [ModFieldRef], [Ref] being a
//   builtin type of MoonBit).

///|
/// ['a repr]
pub struct FfiRepr[A] {
  r_of : (A) -> Valexpr
  r_to : (Valexpr) -> A
}

///|
/// [repr_of r x]
pub fn[A] repr_of(r : FfiRepr[A], x : A) -> Valexpr {
  (r.r_of)(x)
}

///|
/// [repr_to r x]
pub fn[A] repr_to(r : FfiRepr[A], x : Valexpr) -> A {
  (r.r_to)(x)
}

///|
/// [make_repr r_of r_to]
pub fn[A] make_repr(r_of : (A) -> Valexpr, r_to : (Valexpr) -> A) -> FfiRepr[A] {
  { r_of, r_to, }
}

///|
/// [map_repr f g r]
pub fn[A, B] map_repr(f : (A) -> B, g : (B) -> A, r : FfiRepr[A]) -> FfiRepr[B] {
  { r_of: x => (r.r_of)(g(x)), r_to: x => f((r.r_to)(x)), }
}

///|
/// [ind_data]
pub type IndData = (@kernel.Inductive, @kernel.MutualInductiveBody)

///|
/// [binder]
pub type Binder = (@kernel.BinderAnnot, @kernel.Constr)

///|
/// [ModField.t]
pub(all) enum ModField {
  ModFieldRef(@kernel.GlobRef)
  Submodule(@kernel.ModPath)
  Rewrule
}

// Dynamic tags --------------------------------------------------------------

///|
pub let val_exn : @clib.DynTag[IExn] = val_create("exn")

///|
pub let val_exninfo : @clib.DynTag[ExnInfo] = val_create("exninfo")

///|
pub let val_constr : @clib.DynTag[@kernel.Constr] = val_create("constr")

///|
pub let val_ident : @clib.DynTag[String] = val_create("ident")

///|
pub let val_pattern : @clib.DynTag[@pretyping.ConstrPattern] = val_create(
  "pattern",
)

///|
pub let val_preterm : @clib.DynTag[@pretyping.ClosedGlobConstr] = val_create(
  "preterm",
)

///|
pub let val_matching_context : @clib.DynTag[@pretyping.MatchingContext] = val_create(
  "matching_context",
)

///|
pub let val_pp : @clib.DynTag[@lib.Pp] = val_create("pp")

///|
pub let val_evar : @clib.DynTag[Int32] = val_create("evar")

///|
pub let val_sort : @clib.DynTag[@kernel.Sort] = val_create("sort")

///|
pub let val_cast : @clib.DynTag[@kernel.CastKind] = val_create("cast")

///|
pub let val_inductive : @clib.DynTag[@kernel.Inductive] = val_create(
  "inductive",
)

///|
pub let val_constant : @clib.DynTag[@kernel.KerPair] = val_create("constant")

///|
pub let val_constructor : @clib.DynTag[@kernel.Constructor] = val_create(
  "constructor",
)

///|
pub let val_projection : @clib.DynTag[@kernel.Projection] = val_create(
  "projection",
)

///|
pub let val_qvar : @clib.DynTag[@kernel.QVar] = val_create("qvar")

///|
pub let val_case : @clib.DynTag[@kernel.CaseInfo] = val_create("case")

///|
pub let val_binder : @clib.DynTag[Binder] = val_create("binder")

///|
pub let val_instance : @clib.DynTag[@kernel.Instance] = val_create("instance")

///|
pub let val_free : @clib.DynTag[@engine.Fresh] = val_create("free")

///|
pub let val_uint63 : @clib.DynTag[Int64] = val_create("uint63")

///|
pub let val_float : @clib.DynTag[Double] = val_create("float")

///|
pub let val_pstring : @clib.DynTag[Bytes] = val_create("pstring")

///|
pub let val_ind_data : @clib.DynTag[IndData] = val_create("ind_data")

///|
pub let val_transparent_state : @clib.DynTag[@kernel.TransparentState] = val_create(
  "transparent_state",
)

///|
pub let val_pretype_flags : @clib.DynTag[@pretyping.InferenceFlags] = val_create(
  "pretype_flags",
)

///|
pub let val_expected_type : @clib.DynTag[@pretyping.TypingConstraint] = val_create(
  "expected_type",
)

///|
pub let val_reduction : @clib.DynTag[@tactics.RedExpr] = val_create("reduction")

///|
pub let val_rewstrategy : @clib.DynTag[@tactics.Strategy] = val_create(
  "rewstrategy",
)

///|
pub let val_modpath : @clib.DynTag[@kernel.ModPath] = val_create("modpath")

///|
pub let val_module_field : @clib.DynTag[ModField] = val_create("module_field")

///|
pub let val_scheme_kind : @clib.DynTag[String] = val_create("scheme_kind")

// Exception -----------------------------------------------------------------

///|
/// [exception LtacError of KerName.t * valexpr array]: Ltac2-defined
/// exceptions seen from the MoonBit side.
pub(all) suberror LtacError {
  LtacError(@kernel.KerName, Array[Valexpr])
}

// Conversion functions ------------------------------------------------------

///|
/// [valexpr]
pub let valexpr : FfiRepr[Valexpr] = { r_of: obj => obj, r_to: obj => obj, }

///|
pub fn of_unit(_ : Unit) -> Valexpr {
  ValInt(0)
}

///|
pub fn to_unit(v : Valexpr) -> Unit {
  match v {
    ValInt(0) => ()
    _ => abort("Tac2ffi.to_unit: assertion failed")
  }
}

///|
pub let unit : FfiRepr[Unit] = { r_of: of_unit, r_to: to_unit, }

///|
pub fn of_int(n : Int32) -> Valexpr {
  ValInt(n)
}

///|
pub fn to_int(v : Valexpr) -> Int32 {
  match v {
    ValInt(n) => n
    _ => abort("Tac2ffi.to_int: assertion failed")
  }
}

///|
pub let int : FfiRepr[Int32] = { r_of: of_int, r_to: to_int, }

///|
pub fn of_bool(b : Bool) -> Valexpr {
  if b {
    ValInt(0)
  } else {
    ValInt(1)
  }
}

///|
pub fn to_bool(v : Valexpr) -> Bool {
  match v {
    ValInt(0) => true
    ValInt(1) => false
    _ => abort("Tac2ffi.to_bool: assertion failed")
  }
}

///|
pub let bool : FfiRepr[Bool] = { r_of: of_bool, r_to: to_bool, }

///|
pub fn of_char(n : Byte) -> Valexpr {
  ValInt(n.to_int())
}

///|
/// [to_char]: [Char.chr] raises [Invalid_argument] outside 0..255
/// (aborts here).
pub fn to_char(v : Valexpr) -> Byte {
  match v {
    ValInt(n) if n >= 0 && n <= 255 => n.to_byte()
    ValInt(_) => abort("Char.chr")
    _ => abort("Tac2ffi.to_char: assertion failed")
  }
}

///|
pub let char : FfiRepr[Byte] = { r_of: of_char, r_to: to_char, }

///|
pub fn of_bytes(s : FixedArray[Byte]) -> Valexpr {
  ValStr(s)
}

///|
pub fn to_bytes(v : Valexpr) -> FixedArray[Byte] {
  match v {
    ValStr(s) => s
    _ => abort("Tac2ffi.to_bytes: assertion failed")
  }
}

///|
pub let bytes : FfiRepr[FixedArray[Byte]] = { r_of: of_bytes, r_to: to_bytes, }

///|
/// The UTF-8 bytes of a string ([Bytes.of_string]).
pub fn bytes_of_string(s : String) -> FixedArray[Byte] {
  let b = @utf8.encode(s)
  FixedArray::makei(b.length(), i => b[i])
}

///|
/// [Bytes.to_string]: the string of UTF-8 bytes (invalid sequences are
/// replaced).
pub fn string_of_bytes(b : FixedArray[Byte]) -> String {
  let bs = Bytes::makei(b.length(), i => b[i])
  @utf8.decode_lossy(bs)
}

///|
/// [of_string] (copies)
pub fn of_string(s : String) -> Valexpr {
  of_bytes(bytes_of_string(s))
}

///|
/// [to_string] (copies)
pub fn to_string(v : Valexpr) -> String {
  string_of_bytes(to_bytes(v))
}

///|
pub let string : FfiRepr[String] = { r_of: of_string, r_to: to_string, }

///|
pub fn[A] of_list(f : (A) -> Valexpr, l : @list.List[A]) -> Valexpr {
  match l {
    Empty => ValInt(0)
    More(x, tail=l) => ValBlk(0, [f(x), of_list(f, l)])
  }
}

///|
pub fn[A] to_list(f : (Valexpr) -> A, v : Valexpr) -> @list.List[A] {
  let acc = []
  let mut v = v
  while true {
    match v {
      ValInt(0) => break
      ValBlk(0, [x, vl]) => {
        acc.push(f(x))
        v = vl
      }
      _ => abort("Tac2ffi.to_list: assertion failed")
    }
  }
  @list.List::from_array(acc)
}

///|
pub fn[A] list(r : FfiRepr[A]) -> FfiRepr[@list.List[A]] {
  { r_of: l => of_list(r.r_of, l), r_to: l => to_list(r.r_to, l), }
}

///|
pub fn of_closure(cls : Closure) -> Valexpr {
  ValCls(cls)
}

///|
pub let closure : FfiRepr[Closure] = { r_of: of_closure, r_to: to_closure, }

///|
/// [('a, 'b) fun1 = 'a -> 'b Proofview.tactic]
pub type Fun1[A, B] = (A) -> @engine.Tactic[B] raise

///|
pub fn[A, B] of_fun1(
  to_arg : (Valexpr) -> A,
  of_res : (B) -> Valexpr,
  f : (A) -> @engine.Tactic[B] raise,
) -> Valexpr {
  of_closure(
    mk_closure(arity_one, args => {
      @engine.tcl_map(x => of_res(x), f(to_arg(args[0])))
    }),
  )
}

///|
pub fn[A, B] to_fun1(
  of_arg : (A) -> Valexpr,
  to_res : (Valexpr) -> B,
  f : Valexpr,
) -> (A) -> @engine.Tactic[B] raise {
  x => {
    @engine.tcl_map(
      x => to_res(x),
      apply(to_closure(f), @list.List([of_arg(x)])),
    )
  }
}

///|
pub fn[A, B] fun1(
  arg : FfiRepr[A],
  res : FfiRepr[B],
) -> FfiRepr[(A) -> @engine.Tactic[B] raise] {
  {
    r_of: f => of_fun1(arg.r_to, res.r_of, f),
    r_to: f => to_fun1(arg.r_of, res.r_to, f),
  }
}

///|
pub fn[A] thunk(r : FfiRepr[A]) -> FfiRepr[(Unit) -> @engine.Tactic[A] raise] {
  fun1(unit, r)
}

///|
/// [('a, 'b, 'c) fun2 = 'a -> 'b -> 'c Proofview.tactic]
pub type Fun2[A, B, C] = (A, B) -> @engine.Tactic[C] raise

///|
pub fn[A, B, C] of_fun2(
  to_arg1 : (Valexpr) -> A,
  to_arg2 : (Valexpr) -> B,
  of_res : (C) -> Valexpr,
  f : (A, B) -> @engine.Tactic[C] raise,
) -> Valexpr {
  of_closure(
    mk_closure(arity_suc(arity_one), args => {
      @engine.tcl_map(x => of_res(x), f(to_arg1(args[0]), to_arg2(args[1])))
    }),
  )
}

///|
pub fn[A, B, C] to_fun2(
  of_arg1 : (A) -> Valexpr,
  of_arg2 : (B) -> Valexpr,
  to_res : (Valexpr) -> C,
  f : Valexpr,
) -> (A, B) -> @engine.Tactic[C] raise {
  (x, y) => {
    @engine.tcl_map(
      x => to_res(x),
      apply(to_closure(f), @list.List([of_arg1(x), of_arg2(y)])),
    )
  }
}

///|
pub fn[A, B, C] fun2(
  arg1 : FfiRepr[A],
  arg2 : FfiRepr[B],
  res : FfiRepr[C],
) -> FfiRepr[(A, B) -> @engine.Tactic[C] raise] {
  {
    r_of: f => of_fun2(arg1.r_to, arg2.r_to, res.r_of, f),
    r_to: f => to_fun2(arg1.r_of, arg2.r_of, res.r_to, f),
  }
}

///|
/// [('a, 'b, 'c, 'd) fun3 = 'a -> 'b -> 'c -> 'd Proofview.tactic]
pub type Fun3[A, B, C, D] = (A, B, C) -> @engine.Tactic[D] raise

///|
pub fn[A, B, C, D] of_fun3(
  to_arg1 : (Valexpr) -> A,
  to_arg2 : (Valexpr) -> B,
  to_arg3 : (Valexpr) -> C,
  of_res : (D) -> Valexpr,
  f : (A, B, C) -> @engine.Tactic[D] raise,
) -> Valexpr {
  of_closure(
    mk_closure(arity_suc(arity_suc(arity_one)), args => {
      @engine.tcl_map(
        x => of_res(x),
        f(to_arg1(args[0]), to_arg2(args[1]), to_arg3(args[2])),
      )
    }),
  )
}

///|
pub fn[A, B, C, D] to_fun3(
  of_arg1 : (A) -> Valexpr,
  of_arg2 : (B) -> Valexpr,
  of_arg3 : (C) -> Valexpr,
  to_res : (Valexpr) -> D,
  f : Valexpr,
) -> (A, B, C) -> @engine.Tactic[D] raise {
  (x, y, z) => {
    @engine.tcl_map(
      x => to_res(x),
      apply(to_closure(f), @list.List([of_arg1(x), of_arg2(y), of_arg3(z)])),
    )
  }
}

///|
pub fn[A, B, C, D] fun3(
  arg1 : FfiRepr[A],
  arg2 : FfiRepr[B],
  arg3 : FfiRepr[C],
  res : FfiRepr[D],
) -> FfiRepr[(A, B, C) -> @engine.Tactic[D] raise] {
  {
    r_of: f => of_fun3(arg1.r_to, arg2.r_to, arg3.r_to, res.r_of, f),
    r_to: f => to_fun3(arg1.r_of, arg2.r_of, arg3.r_of, res.r_to, f),
  }
}

///|
pub fn[A] of_ext(tag : @clib.DynTag[A], c : A) -> Valexpr {
  ValExt(@clib.Dyn::inj(c, tag))
}

///|
pub fn[A] to_ext(tag : @clib.DynTag[A], v : Valexpr) -> A {
  match v {
    ValExt(d) =>
      match d.prj(tag) {
        Some(x) => x
        None => abort("Tac2ffi.to_ext: assertion failed (" + tag.repr() + ")")
      }
    _ => abort("Tac2ffi.to_ext: assertion failed (" + tag.repr() + ")")
  }
}

///|
pub fn[A] repr_ext(tag : @clib.DynTag[A]) -> FfiRepr[A] {
  { r_of: e => of_ext(tag, e), r_to: e => to_ext(tag, e), }
}

///|
pub fn of_constr(c : @kernel.Constr) -> Valexpr {
  of_ext(val_constr, c)
}

///|
pub fn to_constr(c : Valexpr) -> @kernel.Constr {
  to_ext(val_constr, c)
}

///|
pub let constr : FfiRepr[@kernel.Constr] = repr_ext(val_constr)

///|
pub fn of_matching_context(c : @pretyping.MatchingContext) -> Valexpr {
  of_ext(val_matching_context, c)
}

///|
pub fn to_matching_context(c : Valexpr) -> @pretyping.MatchingContext {
  to_ext(val_matching_context, c)
}

///|
pub let matching_context : FfiRepr[@pretyping.MatchingContext] = repr_ext(
  val_matching_context,
)

///|
pub fn of_preterm(c : @pretyping.ClosedGlobConstr) -> Valexpr {
  of_ext(val_preterm, c)
}

///|
pub fn to_preterm(c : Valexpr) -> @pretyping.ClosedGlobConstr {
  to_ext(val_preterm, c)
}

///|
pub let preterm : FfiRepr[@pretyping.ClosedGlobConstr] = repr_ext(val_preterm)

///|
pub fn of_cast(c : @kernel.CastKind) -> Valexpr {
  of_ext(val_cast, c)
}

///|
pub fn to_cast(c : Valexpr) -> @kernel.CastKind {
  to_ext(val_cast, c)
}

///|
pub let cast : FfiRepr[@kernel.CastKind] = repr_ext(val_cast)

///|
pub fn of_ident(c : String) -> Valexpr {
  of_ext(val_ident, c)
}

///|
pub fn to_ident(c : Valexpr) -> String {
  to_ext(val_ident, c)
}

///|
pub let ident : FfiRepr[String] = repr_ext(val_ident)

///|
pub fn of_pattern(c : @pretyping.ConstrPattern) -> Valexpr {
  of_ext(val_pattern, c)
}

///|
pub fn to_pattern(c : Valexpr) -> @pretyping.ConstrPattern {
  to_ext(val_pattern, c)
}

///|
pub let pattern : FfiRepr[@pretyping.ConstrPattern] = repr_ext(val_pattern)

///|
pub fn of_evar(ev : Int32) -> Valexpr {
  of_ext(val_evar, ev)
}

///|
pub fn to_evar(ev : Valexpr) -> Int32 {
  to_ext(val_evar, ev)
}

///|
pub let evar : FfiRepr[Int32] = repr_ext(val_evar)

///|
pub fn of_sort(s : @kernel.Sort) -> Valexpr {
  of_ext(val_sort, s)
}

///|
pub fn to_sort(s : Valexpr) -> @kernel.Sort {
  to_ext(val_sort, s)
}

///|
pub let sort : FfiRepr[@kernel.Sort] = repr_ext(val_sort)

///|
pub fn of_reduction(r : @tactics.RedExpr) -> Valexpr {
  of_ext(val_reduction, r)
}

///|
pub fn to_reduction(r : Valexpr) -> @tactics.RedExpr {
  to_ext(val_reduction, r)
}

///|
pub let reduction : FfiRepr[@tactics.RedExpr] = repr_ext(val_reduction)

///|
pub fn of_rewstrategy(r : @tactics.Strategy) -> Valexpr {
  of_ext(val_rewstrategy, r)
}

///|
pub fn to_rewstrategy(r : Valexpr) -> @tactics.Strategy {
  to_ext(val_rewstrategy, r)
}

///|
pub let rewstrategy : FfiRepr[@tactics.Strategy] = repr_ext(val_rewstrategy)

///|
/// [rocq_core n]
fn t2ffi_rocq_core(n : String) -> @kernel.KerName {
  @kernel.KerName::make(rocq_prefix, n)
}

///|
/// [internal_err]
let t2ffi_internal_err : @kernel.KerName = t2ffi_rocq_core("Internal")

///|
pub fn of_exninfo(i : ExnInfo) -> Valexpr {
  of_ext(val_exninfo, i)
}

///|
pub fn to_exninfo(v : Valexpr) -> ExnInfo {
  to_ext(val_exninfo, v)
}

///|
pub let exninfo : FfiRepr[ExnInfo] = { r_of: of_exninfo, r_to: to_exninfo, }

///|
/// [of_err]. Invariant: no [LtacError] should be put into a value with tag
/// [val_exn].
pub fn of_err(e : IExn) -> Valexpr {
  of_ext(val_exn, e)
}

///|
pub fn to_err(e : Valexpr) -> IExn {
  to_ext(val_exn, e)
}

///|
pub let err : FfiRepr[IExn] = repr_ext(val_exn)

///|
/// [of_exn] (FIXME upstream: handle backtrace in Ltac2 exceptions)
pub fn of_exn(c : IExn) -> Valexpr {
  match @lib.Loc::strip(c.0) {
    LtacError(kn, c) => ValOpn(kn, c)
    _ => ValOpn(t2ffi_internal_err, [of_err(c)])
  }
}

///|
pub fn to_exn(c : Valexpr) -> IExn {
  match c {
    ValOpn(kn, c) =>
      if kn == t2ffi_internal_err {
        to_err(c[0])
      } else {
        (LtacError(kn, c), exninfo_null)
      }
    _ => abort("Tac2ffi.to_exn: assertion failed")
  }
}

///|
pub let exn : FfiRepr[IExn] = { r_of: of_exn, r_to: to_exn, }

///|
pub fn[A] of_result(of_ok : (A) -> Valexpr, r : Result[A, IExn]) -> Valexpr {
  match r {
    Ok(v) => ValBlk(0, [of_ok(v)])
    Err(e) => ValBlk(1, [of_exn(e)])
  }
}

///|
pub fn[A] to_result(to_ok : (Valexpr) -> A, v : Valexpr) -> Result[A, IExn] {
  match v {
    ValBlk(0, [v]) => Ok(to_ok(v))
    ValBlk(1, [e]) => Err(to_exn(e))
    _ => abort("Tac2ffi.to_result: assertion failed")
  }
}

///|
pub fn[A] result(ok : FfiRepr[A]) -> FfiRepr[Result[A, IExn]] {
  { r_of: r => of_result(ok.r_of, r), r_to: v => to_result(ok.r_to, v), }
}

///|
pub fn[A] of_option(f : (A) -> Valexpr, o : A?) -> Valexpr {
  match o {
    None => ValInt(0)
    Some(c) => ValBlk(0, [f(c)])
  }
}

///|
pub fn[A] to_option(f : (Valexpr) -> A, v : Valexpr) -> A? {
  match v {
    ValInt(0) => None
    ValBlk(0, [c]) => Some(f(c))
    _ => abort("Tac2ffi.to_option: assertion failed")
  }
}

///|
pub fn[A] option(r : FfiRepr[A]) -> FfiRepr[A?] {
  { r_of: l => of_option(r.r_of, l), r_to: l => to_option(r.r_to, l), }
}

///|
pub fn of_pp(c : @lib.Pp) -> Valexpr {
  of_ext(val_pp, c)
}

///|
pub fn to_pp(c : Valexpr) -> @lib.Pp {
  to_ext(val_pp, c)
}

///|
pub let pp : FfiRepr[@lib.Pp] = repr_ext(val_pp)

///|
pub fn of_tuple(cl : Array[Valexpr]) -> Valexpr {
  ValBlk(0, cl)
}

///|
pub fn to_tuple(v : Valexpr) -> Array[Valexpr] {
  match v {
    ValBlk(0, cl) => cl
    _ => abort("Tac2ffi.to_tuple: assertion failed")
  }
}

///|
pub fn[A, B] of_pair(
  f : (A) -> Valexpr,
  g : (B) -> Valexpr,
  p : (A, B),
) -> Valexpr {
  ValBlk(0, [f(p.0), g(p.1)])
}

///|
pub fn[A, B] to_pair(
  f : (Valexpr) -> A,
  g : (Valexpr) -> B,
  v : Valexpr,
) -> (A, B) {
  match v {
    ValBlk(0, [x, y]) => (f(x), g(y))
    _ => abort("Tac2ffi.to_pair: assertion failed")
  }
}

///|
pub fn[A, B] pair(r0 : FfiRepr[A], r1 : FfiRepr[B]) -> FfiRepr[(A, B)] {
  {
    r_of: p => of_pair(r0.r_of, r1.r_of, p),
    r_to: p => to_pair(r0.r_to, r1.r_to, p),
  }
}

///|
pub fn[A, B, C] of_triple(
  f : (A) -> Valexpr,
  g : (B) -> Valexpr,
  h : (C) -> Valexpr,
  p : (A, B, C),
) -> Valexpr {
  ValBlk(0, [f(p.0), g(p.1), h(p.2)])
}

///|
pub fn[A, B, C] to_triple(
  f : (Valexpr) -> A,
  g : (Valexpr) -> B,
  h : (Valexpr) -> C,
  v : Valexpr,
) -> (A, B, C) {
  match v {
    ValBlk(0, [x, y, z]) => (f(x), g(y), h(z))
    _ => abort("Tac2ffi.to_triple: assertion failed")
  }
}

///|
pub fn[A, B, C] triple(
  r0 : FfiRepr[A],
  r1 : FfiRepr[B],
  r2 : FfiRepr[C],
) -> FfiRepr[(A, B, C)] {
  {
    r_of: p => of_triple(r0.r_of, r1.r_of, r2.r_of, p),
    r_to: p => to_triple(r0.r_to, r1.r_to, r2.r_to, p),
  }
}

///|
pub fn[A] of_array(f : (A) -> Valexpr, vl : Array[A]) -> Valexpr {
  ValBlk(0, vl.map(f))
}

///|
pub fn[A] to_array(f : (Valexpr) -> A, v : Valexpr) -> Array[A] {
  match v {
    ValBlk(0, vl) => vl.map(f)
    _ => abort("Tac2ffi.to_array: assertion failed")
  }
}

///|
pub fn[A] array(r : FfiRepr[A]) -> FfiRepr[Array[A]] {
  { r_of: l => of_array(r.r_of, l), r_to: l => to_array(r.r_to, l), }
}

///|
pub fn of_block(b : (Int32, Array[Valexpr])) -> Valexpr {
  ValBlk(b.0, b.1)
}

///|
pub fn to_block(v : Valexpr) -> (Int32, Array[Valexpr]) {
  match v {
    ValBlk(n, args) => (n, args)
    _ => abort("Tac2ffi.to_block: assertion failed")
  }
}

///|
pub let block : FfiRepr[(Int32, Array[Valexpr])] = {
  r_of: of_block,
  r_to: to_block,
}

///|
pub fn of_open(o : (@kernel.KerName, Array[Valexpr])) -> Valexpr {
  ValOpn(o.0, o.1)
}

///|
pub fn to_open(v : Valexpr) -> (@kernel.KerName, Array[Valexpr]) {
  match v {
    ValOpn(kn, args) => (kn, args)
    _ => abort("Tac2ffi.to_open: assertion failed")
  }
}

///|
pub let open_ : FfiRepr[(@kernel.KerName, Array[Valexpr])] = {
  r_of: of_open,
  r_to: to_open,
}

///|
pub fn of_free(n : @engine.Fresh) -> Valexpr {
  of_ext(val_free, n)
}

///|
pub fn to_free(x : Valexpr) -> @engine.Fresh {
  to_ext(val_free, x)
}

///|
pub let free : FfiRepr[@engine.Fresh] = { r_of: of_free, r_to: to_free, }

///|
pub fn of_uint63(n : Int64) -> Valexpr {
  of_ext(val_uint63, n)
}

///|
pub fn to_uint63(x : Valexpr) -> Int64 {
  to_ext(val_uint63, x)
}

///|
pub let uint63 : FfiRepr[Int64] = { r_of: of_uint63, r_to: to_uint63, }

///|
pub fn of_float(f : Double) -> Valexpr {
  of_ext(val_float, f)
}

///|
pub fn to_float(x : Valexpr) -> Double {
  to_ext(val_float, x)
}

///|
pub let float : FfiRepr[Double] = { r_of: of_float, r_to: to_float, }

///|
pub fn of_pstring(s : Bytes) -> Valexpr {
  of_ext(val_pstring, s)
}

///|
pub fn to_pstring(x : Valexpr) -> Bytes {
  to_ext(val_pstring, x)
}

///|
pub let pstring : FfiRepr[Bytes] = { r_of: of_pstring, r_to: to_pstring, }

///|
pub fn of_transparent_state(c : @kernel.TransparentState) -> Valexpr {
  of_ext(val_transparent_state, c)
}

///|
pub fn to_transparent_state(c : Valexpr) -> @kernel.TransparentState {
  to_ext(val_transparent_state, c)
}

///|
pub let transparent_state : FfiRepr[@kernel.TransparentState] = repr_ext(
  val_transparent_state,
)

///|
pub fn of_pretype_flags(c : @pretyping.InferenceFlags) -> Valexpr {
  of_ext(val_pretype_flags, c)
}

///|
pub fn to_pretype_flags(c : Valexpr) -> @pretyping.InferenceFlags {
  to_ext(val_pretype_flags, c)
}

///|
pub let pretype_flags : FfiRepr[@pretyping.InferenceFlags] = repr_ext(
  val_pretype_flags,
)

///|
pub fn of_expected_type(c : @pretyping.TypingConstraint) -> Valexpr {
  of_ext(val_expected_type, c)
}

///|
pub fn to_expected_type(c : Valexpr) -> @pretyping.TypingConstraint {
  to_ext(val_expected_type, c)
}

///|
pub let expected_type : FfiRepr[@pretyping.TypingConstraint] = repr_ext(
  val_expected_type,
)

///|
pub fn of_ind_data(c : IndData) -> Valexpr {
  of_ext(val_ind_data, c)
}

///|
pub fn to_ind_data(c : Valexpr) -> IndData {
  to_ext(val_ind_data, c)
}

///|
pub let ind_data : FfiRepr[IndData] = repr_ext(val_ind_data)

///|
pub fn of_inductive(c : @kernel.Inductive) -> Valexpr {
  of_ext(val_inductive, c)
}

///|
pub fn to_inductive(c : Valexpr) -> @kernel.Inductive {
  to_ext(val_inductive, c)
}

///|
pub let inductive : FfiRepr[@kernel.Inductive] = repr_ext(val_inductive)

///|
pub fn of_constant(c : @kernel.KerPair) -> Valexpr {
  of_ext(val_constant, c)
}

///|
pub fn to_constant(c : Valexpr) -> @kernel.KerPair {
  to_ext(val_constant, c)
}

///|
pub let constant : FfiRepr[@kernel.KerPair] = repr_ext(val_constant)

///|
pub fn of_constructor(c : @kernel.Constructor) -> Valexpr {
  of_ext(val_constructor, c)
}

///|
pub fn to_constructor(c : Valexpr) -> @kernel.Constructor {
  to_ext(val_constructor, c)
}

///|
pub let constructor : FfiRepr[@kernel.Constructor] = repr_ext(val_constructor)

///|
pub fn of_projection(c : @kernel.Projection) -> Valexpr {
  of_ext(val_projection, c)
}

///|
pub fn to_projection(c : Valexpr) -> @kernel.Projection {
  to_ext(val_projection, c)
}

///|
pub let projection : FfiRepr[@kernel.Projection] = repr_ext(val_projection)

///|
pub fn of_qvar(c : @kernel.QVar) -> Valexpr {
  of_ext(val_qvar, c)
}

///|
pub fn to_qvar(c : Valexpr) -> @kernel.QVar {
  to_ext(val_qvar, c)
}

///|
pub let qvar : FfiRepr[@kernel.QVar] = repr_ext(val_qvar)

///|
pub fn of_case(c : @kernel.CaseInfo) -> Valexpr {
  of_ext(val_case, c)
}

///|
pub fn to_case(c : Valexpr) -> @kernel.CaseInfo {
  to_ext(val_case, c)
}

///|
pub let case : FfiRepr[@kernel.CaseInfo] = repr_ext(val_case)

///|
pub fn of_binder(c : Binder) -> Valexpr {
  of_ext(val_binder, c)
}

///|
pub fn to_binder(c : Valexpr) -> Binder {
  to_ext(val_binder, c)
}

///|
pub let binder : FfiRepr[Binder] = repr_ext(val_binder)

///|
pub fn of_instance(c : @kernel.Instance) -> Valexpr {
  of_ext(val_instance, c)
}

///|
pub fn to_instance(c : Valexpr) -> @kernel.Instance {
  to_ext(val_instance, c)
}

///|
pub let instance : FfiRepr[@kernel.Instance] = repr_ext(val_instance)

///|
pub fn of_modpath(c : @kernel.ModPath) -> Valexpr {
  of_ext(val_modpath, c)
}

///|
pub fn to_modpath(c : Valexpr) -> @kernel.ModPath {
  to_ext(val_modpath, c)
}

///|
pub let modpath : FfiRepr[@kernel.ModPath] = repr_ext(val_modpath)

///|
pub fn of_scheme_kind(c : String) -> Valexpr {
  of_ext(val_scheme_kind, c)
}

///|
pub fn to_scheme_kind(c : Valexpr) -> String {
  to_ext(val_scheme_kind, c)
}

///|
pub let scheme_kind : FfiRepr[String] = repr_ext(val_scheme_kind)

///|
pub fn of_module_field(c : ModField) -> Valexpr {
  of_ext(val_module_field, c)
}

///|
pub fn to_module_field(c : Valexpr) -> ModField {
  to_ext(val_module_field, c)
}

///|
pub let module_field : FfiRepr[ModField] = repr_ext(val_module_field)

///|
pub fn of_reference(r : @kernel.GlobRef) -> Valexpr {
  match r {
    VarRef(id) => ValBlk(0, [of_ident(id)])
    ConstRef(cst) => ValBlk(1, [of_constant(cst)])
    IndRef(ind) => ValBlk(2, [of_inductive(ind)])
    ConstructRef(cstr) => ValBlk(3, [of_constructor(cstr)])
  }
}

///|
pub fn to_reference(v : Valexpr) -> @kernel.GlobRef {
  match v {
    ValBlk(0, [id]) => VarRef(to_ident(id))
    ValBlk(1, [cst]) => ConstRef(to_constant(cst))
    ValBlk(2, [ind]) => IndRef(to_inductive(ind))
    ValBlk(3, [cstr]) => ConstructRef(to_constructor(cstr))
    _ => abort("Tac2ffi.to_reference: assertion failed")
  }
}

///|
pub let reference : FfiRepr[@kernel.GlobRef] = {
  r_of: of_reference,
  r_to: to_reference,
}

///|
pub fn of_strategy_level(l : @kernel.OracleLevel) -> Valexpr {
  match l {
    Expand => ValInt(0)
    Opaque => ValInt(1)
    Level(n) => ValBlk(0, [of_int(n)])
  }
}

///|
pub fn to_strategy_level(v : Valexpr) -> @kernel.OracleLevel {
  match v {
    ValInt(0) => Expand
    ValInt(1) => Opaque
    ValBlk(0, [n]) => Level(to_int(n))
    _ => abort("Tac2ffi.to_strategy_level: assertion failed")
  }
}

///|
pub let strategy_level : FfiRepr[@kernel.OracleLevel] = {
  r_of: of_strategy_level,
  r_to: to_strategy_level,
}

///|
pub let err_notfocussed : Error = LtacError(t2ffi_rocq_core("Not_focussed"), [])

///|
pub let err_outofbounds : Error = LtacError(t2ffi_rocq_core("Out_of_bounds"), [])

///|
pub let err_notfound : Error = LtacError(t2ffi_rocq_core("Not_found"), [])

///|
pub let err_matchfailure : Error = LtacError(t2ffi_rocq_core("Match_failure"), [])

///|
pub let err_division_by_zero : Error = LtacError(
  t2ffi_rocq_core("Division_by_zero"),
  [],
)

///|
pub fn err_invalid_arg(msg : @lib.Pp) -> Error {
  LtacError(t2ffi_rocq_core("Invalid_argument"), [of_option(of_pp, Some(msg))])
}
