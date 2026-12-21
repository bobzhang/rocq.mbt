// The WebAssembly backend of the native compiler (no upstream counterpart:
// it replaces the printing of mllambda to OCaml at the end of
// kernel/nativecode.ml and the OCaml compiler).
//
// A compilation unit (the [Global] list of Nativecode) becomes a Wasm GC
// module written in the text format, made of the runtime (runtime.wat, the
// counterpart of kernel/nativevalues.ml) followed by the generated code:
// - A [Glet] of a function ([MLlam]), a [Gletcase] and the [Gtbl*] with
//   parameters become Wasm functions with the closure calling convention
//   (the closure itself, then the arguments; more than 6 arguments are
//   passed in an array) and a global holding the closure. The limit works
//   around a Wasmoon bug: a tail call to a function of 8 or more
//   parameters does not run in constant stack
//   (https://github.com/Milky2018/wasmoon/issues/700; see [max_direct]).
// - The other globals are computed, in order, by the exported function
//   [init] (which thus runs the computation of a query).
// - Local functions ([MLlam], [MLletrec]) are closure-converted: their free
//   variables are copied into an environment array (shared, with the
//   closures themselves, by the functions of a [MLletrec]).
// - Calls of known functions with the right number of arguments are direct;
//   the other ones go through the runtime's [apply] functions. Calls in tail
//   position are tail calls ([return_call]).
// - Globals of other modules (constants and inductives already compiled)
//   are imported from the module registered under their prefix.
// - The symbols are numbered from the global [sym_base], set by the host
//   before [init] (the host keeps the symbols of the session).

///|
priv enum GInfo {
  /// function, closure global, arity
  GIFun(String, String, Int32)
  /// global (computed by init)
  GIVal(String)
}

///|
/// The first inconsistency met while generating a module (reported by
/// [wat_of_globals] as a [NativeError] instead of aborting).
let wasm_error : Ref[String?] = Ref(None)

///|
fn wasm_fail(msg : String) -> Unit {
  if wasm_error.val is None {
    wasm_error.val = Some("Nativewasm: " + msg)
  }
}

///|
priv struct WMod {
  symbols : Array[Symbol]
  ginfo : Map[String, GInfo]
  imports : Map[String, String] // "prefix\x00name" -> global
  import_text : StringBuilder
  globals_text : StringBuilder
  funcs_text : StringBuilder
  elems : Array[String]
  pool : Map[String, String] // constants
  pool_init : StringBuilder
  exports : Map[String, Bool]
  data : Array[Bytes]
  mut counter : Int32
}

///|
priv enum Cont {
  Ret
  Br(String)
}

///|
priv struct FCtx {
  m : WMod
  params : Map[Int32, Bool]
  locals : Map[Int32, Bool]
  temps : Array[(String, String)]
  known : Map[Int32, (String, Int32)]
  /// globals that are local variables in this function (cofix knots)
  local_globals : Map[String, Int32]
}

///|
fn WMod::fresh(self : WMod, base : String) -> String {
  self.counter += 1
  "$" + base + self.counter.to_string()
}

///|
fn new_fctx(m : WMod) -> FCtx {
  { m, params: {}, locals: {}, temps: [], known: {}, local_globals: {}, }
}

///|
fn FCtx::temp(self : FCtx, ty : String) -> String {
  let name = self.m.fresh("t")
  self.temps.push((name, ty))
  name
}

///|
fn FCtx::lname(self : FCtx, l : LName) -> String {
  if !self.params.contains(l.luid) {
    self.locals[l.luid] = true
  }
  lname_of_luid(l.luid)
}

///|
fn lname_of_luid(luid : Int32) -> String {
  if luid < 0 {
    "$y" + (-luid).to_string()
  } else {
    "$x" + luid.to_string()
  }
}

///|
fn FCtx::decls(self : FCtx) -> String {
  let sb = StringBuilder()
  let ls = self.locals.keys().collect()
  ls.sort()
  for l in ls {
    sb.write_string(" (local \{lname_of_luid(l)} eqref)")
  }
  for t in self.temps {
    sb.write_string(" (local \{t.0} \{t.1})")
  }
  sb.to_string()
}

///|
fn sym_code(i : Int32) -> String {
  "(i32.add (global.get $sym_base) (i32.const \{i}))"
}

///|
fn WMod::push_symbol(self : WMod, s : Symbol) -> Int32 {
  let i = self.symbols.length()
  self.symbols.push(s)
  i
}

///|
/// The largest arity passed in Wasm parameters (with the closure: 7
/// parameters); larger ones use an argument array. Workaround for
/// https://github.com/Milky2018/wasmoon/issues/700 (tail calls to functions
/// of 8 or more parameters grow the stack); the [6]s below are this limit.
let max_direct : Int32 = 6

///|
fn fn_type(arity : Int32) -> String {
  if arity <= max_direct {
    "$fn" + arity.to_string()
  } else {
    "$fnN"
  }
}

///|
fn cl_type(arity : Int32) -> String {
  if arity <= max_direct {
    "$cl" + arity.to_string()
  } else {
    "$clN"
  }
}

///|
/// A global of the module, by name.
fn WMod::global_ref(self : WMod, g : GName) -> String {
  let prefix = prefix_of_gname(g)
  if prefix != "" {
    let name = export_name_of_gname(g)
    let key = prefix + "\u{0}" + name
    match self.imports.get(key) {
      Some(v) => v
      None => {
        let v = self.fresh("i")
        self.imports[key] = v
        self.import_text.write_string(
          "  (import \{wat_string(prefix)} \{wat_string(name)} (global \{v} (mut eqref)))\n",
        )
        v
      }
    }
  } else {
    match self.ginfo.get(string_of_gname(g)) {
      Some(GIFun(_, v, _)) | Some(GIVal(v)) => v
      None => {
        wasm_fail("unknown global " + string_of_gname(g))
        "$missing"
      }
    }
  }
}

///|
fn wat_string(s : String) -> String {
  wat_bytes(@utf8.encode(s))
}

///|
fn wat_bytes(b : Bytes) -> String {
  let sb = StringBuilder()
  sb.write_char('"')
  let hex = "0123456789abcdef"
  for c in b {
    let c = c.to_int()
    if c >= 0x20 && c < 0x7f && c != '"'.to_int() && c != '\\'.to_int() {
      sb.write_char(Int32::unsafe_to_char(c))
    } else {
      sb.write_char('\\')
      sb.write_char(hex[c >> 4].to_int().unsafe_to_char())
      sb.write_char(hex[c & 15].to_int().unsafe_to_char())
    }
  }
  sb.write_char('"')
  sb.to_string()
}

///|
/// A constant of the pool (boxed integers, floats and strings are
/// allocated once, by init).
fn WMod::pool_const(self : WMod, key : String, code : String) -> String {
  match self.pool.get(key) {
    Some(v) => "(global.get \{v})"
    None => {
      let v = self.fresh("c")
      self.pool[key] = v
      self.globals_text.write_string(
        "  (global \{v} (mut eqref) (ref.null eq))\n",
      )
      self.pool_init.write_string("    (global.set \{v} \{code})\n")
      "(global.get \{v})"
    }
  }
}

///|
fn WMod::string_code(self : WMod, s : Bytes) -> String {
  let d = self.data.length()
  self.data.push(s)
  "(struct.new $str (array.new_data $bytes $d\{d} (i32.const 0) (i32.const \{s.length()})))"
}

///|
/// The number of nodes of [v], up to [limit].
fn nvalue_size(v : NValue, limit : Int32) -> Int32 {
  match v {
    NBlock(_, args) => {
      let mut n = 1
      for a in args {
        if n >= limit {
          break
        }
        n += nvalue_size(a, limit - n)
      }
      n
    }
    _ => 1
  }
}

///|
/// Constants of more nodes are built by flat code ([nvalue_flat]).
let nvalue_flat_threshold : Int32 = 64

///|
/// The code pushing [v] on the runtime's value stack, in postfix order.
/// A loop with an explicit stack (a unary number nests as deep as it is
/// large): an entry [(v, true)] is a block whose fields are pushed.
fn WMod::nvalue_flat(self : WMod, b : StringBuilder, v : NValue) -> Unit {
  let todo : Array[(NValue, Bool)] = [(v, false)]
  while todo.pop() is Some((v, fields_done)) {
    match v {
      NBlock(tag, args) =>
        if fields_done {
          b.write_string(
            "(call $vs_block (i32.const \{tag}) (i32.const \{args.length()}))\n",
          )
        } else {
          todo.push((v, true))
          for i = args.length() - 1; i >= 0; i = i - 1 {
            todo.push((args[i], false))
          }
        }
      _ => b.write_string("(call $vs_push \{self.nvalue_code(v)})\n")
    }
  }
}

///|
fn WMod::nvalue_code(self : WMod, v : NValue) -> String {
  match v {
    NBlock(_, _) if nvalue_size(v, nvalue_flat_threshold + 1) >
      nvalue_flat_threshold => {
      // e.g. a unary natural number: no deeply nested expression (which the
      // text parser and the JIT handle slowly)
      let b = StringBuilder()
      b.write_string("(block (result eqref)\n")
      self.nvalue_flat(b, v)
      b.write_string("(call $vs_pop))")
      b.to_string()
    }
    NConst(t) => "(ref.i31 (i32.const \{t}))"
    NUint(i) => "(struct.new $int (i64.const \{i}))"
    NFloat(f) =>
      "(struct.new $float (f64.reinterpret_i64 (i64.const \{f.reinterpret_as_int64()})))"
    NString(s) => self.string_code(s)
    NBlock(tag, args) => {
      let sb = StringBuilder()
      sb.write_string(
        "(struct.new $block (i32.const \{tag}) (array.new_fixed $arr \{args.length()}",
      )
      for a in args {
        sb.write_char(' ')
        sb.write_string(self.nvalue_code(a))
      }
      sb.write_string("))")
      sb.to_string()
    }
  }
}

// ---------------------------------------------------------------------------
// Expressions

///|
/// The symbol argument of a primitive.
fn sym_of(e : ML) -> String {
  match e {
    MLprimitive(
      Get_name
      | Get_const
      | Get_match
      | Get_ind
      | Get_evar
      | Get_proj
      | Get_rec_pos,
      [MLint(i)],
    ) => sym_code(i)
    MLprimitive(MLmagic, [e]) => sym_of(e)
    _ => {
      wasm_fail("symbol expected")
      "(i32.const 0)"
    }
  }
}

///|
fn prim_name(op : @kernel.CPrimitive) -> String {
  op.to_string()
}

///|
fn FCtx::cond(self : FCtx, b : StringBuilder, e : ML) -> Unit {
  match e {
    MLisaccu(_, _, x) => {
      b.write_string("(ref.test (ref $accu) ")
      self.expr(b, x)
      b.write_string(")")
    }
    MLprimitive(Is_int, [x]) => {
      b.write_string("(ref.test (ref $int) ")
      self.expr(b, x)
      b.write_string(")")
    }
    MLprimitive(Is_float, [x]) => {
      b.write_string("(ref.test (ref $float) ")
      self.expr(b, x)
      b.write_string(")")
    }
    MLprimitive(Is_string, [x]) => {
      b.write_string("(ref.test (ref $str) ")
      self.expr(b, x)
      b.write_string(")")
    }
    MLprimitive(Is_parray, [x]) => {
      b.write_string("(ref.test (ref $parray) ")
      self.expr(b, x)
      b.write_string(")")
    }
    MLprimitive(MLand, [x, y]) => {
      b.write_string("(i32.and ")
      self.cond(b, x)
      b.write_char(' ')
      self.cond(b, y)
      b.write_string(")")
    }
    MLprimitive(MLnot, [x]) => {
      b.write_string("(i32.eqz ")
      self.cond(b, x)
      b.write_string(")")
    }
    MLprimitive(MLmagic, [x]) => self.cond(b, x)
    _ => {
      wasm_fail("condition expected")
      b.write_string("(i32.const 0)")
    }
  }
}

///|
fn FCtx::args(self : FCtx, b : StringBuilder, args : ArrayView[ML]) -> Unit {
  for a in args {
    b.write_char(' ')
    self.expr(b, a)
  }
}

///|
fn FCtx::array(self : FCtx, b : StringBuilder, args : ArrayView[ML]) -> Unit {
  if args.length() <= 64 {
    b.write_string("(array.new_fixed $arr \{args.length()}")
    self.args(b, args)
    b.write_string(")")
  } else {
    // large arrays (e.g. primitive array literals): array.new_fixed is
    // limited to 10000 operands in V8, and its operands are all live at
    // once; fill a fresh array instead
    let t = self.temp("(ref null $arr)")
    b.write_string(
      "(block (result (ref $arr)) (local.set \{t} (array.new_default $arr (i32.const \{args.length()})))\n",
    )
    for i, a in args {
      b.write_string("(array.set $arr (local.get \{t}) (i32.const \{i}) ")
      self.expr(b, a)
      b.write_string(")\n")
    }
    b.write_string("(ref.as_non_null (local.get \{t})))")
  }
}

///|
/// Generic application of the value of [f] to [args].
fn FCtx::apply_gen(
  self : FCtx,
  b : StringBuilder,
  f : (StringBuilder) -> Unit,
  args : ArrayView[ML],
  tail : Bool,
) -> Unit {
  let call = if tail { "return_call" } else { "call" }
  let n = args.length()
  if n == 0 {
    f(b)
  } else if n <= max_direct {
    b.write_string("(\{call} $apply\{n} ")
    f(b)
    self.args(b, args)
    b.write_string(")")
  } else {
    b.write_string("(\{call} $apply_gen ")
    f(b)
    b.write_char(' ')
    self.array(b, args)
    b.write_string(")")
  }
}

///|
/// Direct call of the known function [fname] of arity [ar], whose closure
/// is [self_].
fn FCtx::direct(
  self : FCtx,
  b : StringBuilder,
  fname : String,
  ar : Int32,
  self_ : String,
  clos : String,
  args : ArrayView[ML],
  tail : Bool,
) -> Unit {
  let n = args.length()
  if n < ar {
    self.apply_gen(b, b => b.write_string(clos), args, tail)
  } else if n == ar {
    let call = if tail { "return_call" } else { "call" }
    b.write_string("(\{call} \{fname} \{self_}")
    if ar <= max_direct {
      self.args(b, args)
    } else {
      b.write_char(' ')
      self.array(b, args)
    }
    b.write_string(")")
  } else {
    let head = (b : StringBuilder) => {
      self.direct(b, fname, ar, self_, clos, args[0:ar], false)
    }
    self.apply_gen(b, head, args[ar:], tail)
  }
}

///|
fn FCtx::app(
  self : FCtx,
  b : StringBuilder,
  f : ML,
  args : Array[ML],
  tail : Bool,
) -> Unit {
  let call = if tail { "return_call" } else { "call" }
  match f {
    _ if args.is_empty() => self.expr(b, f)
    MLglobal(Ginternal("Lazy.force")) if args.length() == 1 => {
      b.write_string("(\{call} $force_lazy ")
      self.expr(b, args[0])
      b.write_string(")")
    }
    // (Lazy.force c) a1 ... an (flattened applications)
    MLglobal(Ginternal("Lazy.force")) => {
      let head = (b : StringBuilder) => {
        b.write_string("(call $force_lazy ")
        self.expr(b, args[0])
        b.write_string(")")
      }
      self.apply_gen(b, head, args[1:].to_owned(), tail)
    }
    MLprimitive(Coq_primitive(op, true), [k]) => {
      b.write_string("(\{call} $ck_\{prim_name(op)} ")
      self.expr(b, k)
      self.args(b, args)
      b.write_string(")")
    }
    MLapp(f1, args1) => self.app(b, f1, args1 + args, tail)
    MLglobal(g) if !self.local_globals.contains(string_of_gname(g)) &&
      prefix_of_gname(g) == "" &&
      self.m.ginfo.get(string_of_gname(g)) is Some(GIFun(fname, cg, ar)) =>
      self.direct(
        b,
        fname,
        ar,
        "(ref.null eq)",
        "(global.get \{cg})",
        args,
        tail,
      )
    MLlocal(x) if self.known.get(x.luid) is Some((fname, ar)) => {
      let l = "(local.get \{self.lname(x)})"
      self.direct(b, fname, ar, l, l, args, tail)
    }
    _ => self.apply_gen(b, b => self.expr(b, f), args, tail)
  }
}

///|
fn FCtx::expr(self : FCtx, b : StringBuilder, e : ML) -> Unit {
  match e {
    MLlocal(x) => b.write_string("(local.get \{self.lname(x)})")
    MLglobal(g) =>
      match self.local_globals.get(string_of_gname(g)) {
        Some(luid) => b.write_string("(local.get \{lname_of_luid(luid)})")
        None => b.write_string("(global.get \{self.m.global_ref(g)})")
      }
    MLprimitive(p, args) => self.prim(b, p, args)
    MLlam(params, body) => self.closure(b, params, body)
    MLletrec(defs, body) => {
      b.write_string("(block (result eqref) ")
      self.bind_rec(b, defs)
      self.expr(b, body)
      b.write_string(")")
    }
    MLlet(x, def, body) => {
      b.write_string("(block (result eqref) (local.set \{self.lname(x)} ")
      self.expr(b, def)
      b.write_string(") ")
      self.expr(b, body)
      b.write_string(")")
    }
    MLapp(f, args) => self.app(b, f, args, false)
    MLif(c, e1, e2) => {
      b.write_string("(if (result eqref) ")
      self.cond(b, c)
      b.write_string(" (then ")
      self.expr(b, e1)
      b.write_string(") (else ")
      self.expr(b, e2)
      b.write_string("))")
    }
    MLmatch(_) => {
      let l = self.m.fresh("out")
      b.write_string("(block \{l} (result eqref) ")
      self.stmt(b, e, Br(l))
      b.write_string(" (unreachable))")
    }
    MLconstruct(_, _, tag, args) => {
      b.write_string("(struct.new $block (i32.const \{tag}) ")
      self.array(b, args)
      b.write_string(")")
    }
    MLint(_) | MLuint(_) | MLfloat(_) | MLstring(_) => {
      wasm_fail("unboxed constant")
      b.write_string("(ref.null eq)")
    }
    MLsetref(r, x) => {
      b.write_string("(block (result eqref) (global.set $\{r} ")
      self.expr(b, x)
      b.write_string(") (ref.null eq))")
    }
    MLsequence(x, y) => {
      b.write_string("(block (result eqref) (drop ")
      self.expr(b, x)
      b.write_string(") ")
      self.expr(b, y)
      b.write_string(")")
    }
    MLarray(args) => self.array(b, args)
    MLisaccu(_) => {
      wasm_fail("MLisaccu as a value")
      b.write_string("(ref.null eq)")
    }
  }
}

///|
fn FCtx::call_rt(
  self : FCtx,
  b : StringBuilder,
  f : String,
  args : ArrayView[ML],
) -> Unit {
  b.write_string("(call $\{f}")
  self.args(b, args)
  b.write_string(")")
}

///|
fn FCtx::cast_accu(self : FCtx, b : StringBuilder, e : ML) -> Unit {
  let e = match e {
    MLprimitive(Cast_accu, [x]) => x
    _ => e
  }
  b.write_string("(ref.cast (ref $accu) ")
  self.expr(b, e)
  b.write_string(")")
}

///|
fn FCtx::prim(
  self : FCtx,
  b : StringBuilder,
  p : Primitive,
  args : Array[ML],
) -> Unit {
  match (p, args) {
    (Mk_prod, [n, dom, codom]) => {
      b.write_string("(call $mk_prod \{sym_of(n)}")
      self.args(b, [dom, codom])
      b.write_string(")")
    }
    (Mk_sort, [s]) => self.call_rt(b, "mk_sort_accu", [s])
    (Mk_ind, [s, u]) => {
      b.write_string("(call $mk_ind_accu \{sym_of(s)} ")
      self.expr(b, u)
      b.write_string(")")
    }
    (Mk_const, [s, u]) => {
      b.write_string("(call $mk_constant_accu \{sym_of(s)} ")
      self.expr(b, u)
      b.write_string(")")
    }
    (Mk_sw, [s, c, pred, cn]) => {
      b.write_string("(call $mk_sw_accu \{sym_of(s)} ")
      self.cast_accu(b, c)
      self.args(b, [pred, cn])
      b.write_string(")")
    }
    (Mk_fix(_, pos), [rp, t, n]) => {
      b.write_string("(call $mk_fix_accu \{sym_of(rp)} (i32.const \{pos})")
      self.args(b, [t, n])
      b.write_string(")")
    }
    (Mk_cofix(pos), [t, n, body, a]) => {
      b.write_string("(call $mk_cofix_accu (i32.const \{pos})")
      self.args(b, [t, n, body, a])
      b.write_string(")")
    }
    (Mk_rel(i), []) => b.write_string("(call $mk_rel_accu (i32.const \{i}))")
    (Mk_var(id), []) => {
      let i = self.m.push_symbol(SymbName(Name(id)))
      b.write_string("(call $mk_var_accu \{sym_code(i)})")
    }
    (Mk_proj, [s, c]) => {
      b.write_string("(call $mk_proj_accu \{sym_of(s)} ")
      self.cast_accu(b, c)
      b.write_string(")")
    }
    (Cast_accu | MLmagic, [x]) => self.expr(b, x)
    (Array_get, [a, MLint(i)]) => {
      b.write_string("(array.get $arr (ref.cast (ref $arr) ")
      self.expr(b, a)
      b.write_string(") (i32.const \{i}))")
    }
    (Force_cofix, [x]) => self.call_rt(b, "force_cofix", [x])
    (Mk_uint, [MLuint(i)]) =>
      b.write_string(
        self.m.pool_const(
          "u" + i.to_string(),
          "(struct.new $int (i64.const \{i}))",
        ),
      )
    (Mk_float, [MLfloat(f)]) => {
      let bits = f.reinterpret_as_int64()
      b.write_string(
        self.m.pool_const(
          "f" + bits.to_string(),
          "(struct.new $float (f64.reinterpret_i64 (i64.const \{bits})))",
        ),
      )
    }
    (Mk_string, [MLstring(s)]) => {
      let code = self.m.string_code(s)
      b.write_string(
        self.m.pool_const("s" + self.m.data.length().to_string(), code),
      )
    }
    (Mk_int, [MLint(t)]) => b.write_string("(ref.i31 (i32.const \{t}))")
    (Mk_evar, [s, a]) => {
      b.write_string("(call $mk_evar_accu \{sym_of(s)} ")
      self.expr(b, a)
      b.write_string(")")
    }
    (MLsubst_instance_instance, [u, i]) =>
      self.call_rt(b, "subst_instance_instance", [u, i])
    (MLsubst_instance_sort, [u, s]) =>
      self.call_rt(b, "subst_instance_sort", [u, s])
    (MLparray_of_array, [MLarray(a), def]) => {
      b.write_string("(struct.new $parray (struct.new $parr ")
      self.array(b, a)
      b.write_char(' ')
      self.expr(b, def)
      b.write_string("))")
    }
    (MLparray_of_array, [a, def]) =>
      self.call_rt(b, "parray_of_array", [a, def])
    (Get_value, [MLint(i)]) => b.write_string("(global.get $sv\{i})")
    (Get_instance, [MLint(i)]) =>
      b.write_string("(call $get_instance \{sym_code(i)})")
    (Get_sort, [MLint(i)]) => b.write_string("(call $get_sort \{sym_code(i)})")
    (Lazy, [t]) => {
      b.write_string("(call $mk_lazy ")
      self.closure(b, [{ lname: Anonymous, luid: -1 - self.m.counter, }], t)
      self.m.counter += 1
      b.write_string(")")
    }
    (Coq_primitive(op, false), args) =>
      self.call_rt(b, "nc_" + prim_name(op), args)
    (Mk_empty_instance, []) => b.write_string("(call $empty_instance)")
    (Mk_fix(_), _) | (Coq_primitive(_, true), _) => {
      wasm_fail("unapplied primitive")
      b.write_string("(ref.null eq)")
    }
    _ => {
      wasm_fail("unexpected primitive")
      b.write_string("(ref.null eq)")
    }
  }
}

// ---------------------------------------------------------------------------
// Statements (code that ends by a transfer of control: [return] or a branch
// to a block whose value is that of the statement)

///|
fn FCtx::stmt(self : FCtx, b : StringBuilder, e : ML, k : Cont) -> Unit {
  match e {
    MLlet(x, def, body) => {
      b.write_string("(local.set \{self.lname(x)} ")
      self.expr(b, def)
      b.write_string(")\n")
      self.stmt(b, body, k)
    }
    MLletrec(defs, body) => {
      self.bind_rec(b, defs)
      self.stmt(b, body, k)
    }
    MLif(c, e1, e2) => {
      b.write_string("(if ")
      self.cond(b, c)
      b.write_string(" (then ")
      self.stmt(b, e1, k)
      b.write_string(") (else ")
      self.stmt(b, e2, k)
      b.write_string(")) (unreachable)\n")
    }
    MLmatch(_, a, accu, bs) => self.match_(b, a, accu, bs, k)
    MLsequence(x, y) => {
      b.write_string("(drop ")
      self.expr(b, x)
      b.write_string(")\n")
      self.stmt(b, y, k)
    }
    MLapp(f, args) if !args.is_empty() && k is Ret => self.app(b, f, args, true)
    _ =>
      match k {
        Ret => {
          b.write_string("(return ")
          self.expr(b, e)
          b.write_string(")")
        }
        Br(l) => {
          b.write_string("(br \{l} ")
          self.expr(b, e)
          b.write_string(")")
        }
      }
  }
}

///|
/// [switch scrut cases default]: dispatch on the i32 [scrut]; [cases.(t)]
/// is the code of the tag [t] (None: [default]).
fn FCtx::switch(
  self : FCtx,
  b : StringBuilder,
  scrut : String,
  cases : Array[String?],
) -> Unit {
  let labels = cases.map(_ => self.m.fresh("c"))
  let ldef = self.m.fresh("d")
  b.write_string("(block \{ldef}\n")
  for i = cases.length() - 1; i >= 0; i = i - 1 {
    if cases[i] is Some(_) {
      b.write_string("(block \{labels[i]}\n")
    }
  }
  b.write_string("(br_table")
  for i, c in cases {
    match c {
      Some(_) => b.write_string(" " + labels[i])
      None => b.write_string(" " + ldef)
    }
  }
  b.write_string(" \{ldef} \{scrut})\n")
  for c in cases {
    if c is Some(code) {
      b.write_string(")\n")
      b.write_string(code)
      b.write_string("\n")
    }
  }
  b.write_string(") (unreachable)\n")
}

///|
fn FCtx::match_(
  self : FCtx,
  b : StringBuilder,
  a : ML,
  accu : ML,
  bs : Array[(Array[MLPattern], ML)],
  k : Cont,
) -> Unit {
  let s = match a {
    MLlocal(x) => "(local.get \{self.lname(x)})"
    _ => {
      let t = self.temp("eqref")
      b.write_string("(local.set \{t} ")
      self.expr(b, a)
      b.write_string(")\n")
      "(local.get \{t})"
    }
  }
  let body_labels = bs.map(_ => self.m.fresh("b"))
  for i = bs.length() - 1; i >= 0; i = i - 1 {
    b.write_string("(block \{body_labels[i]}\n")
  }
  // accumulator
  b.write_string("(if (ref.test (ref $accu) \{s}) (then ")
  self.stmt(b, accu, k)
  b.write_string("))\n")
  // constant constructors and blocks
  let mut nconst = 0
  let mut nblock = 0
  for br in bs {
    for p in br.0 {
      match p {
        ConstPattern(t) => nconst = @cmp.maximum(nconst, t + 1)
        NonConstPattern(t, _) => nblock = @cmp.maximum(nblock, t + 1)
      }
    }
  }
  let const_cases : Array[String?] = Array::make(nconst, None)
  let block_cases : Array[String?] = Array::make(nblock, None)
  let fields = self.temp("(ref null $arr)")
  for i, br in bs {
    for p in br.0 {
      match p {
        ConstPattern(t) => const_cases[t] = Some("(br \{body_labels[i]})")
        NonConstPattern(t, args) => {
          let cb = StringBuilder()
          for j, arg in args {
            if arg is Some(x) {
              cb.write_string(
                "(local.set \{self.lname(x)} (array.get $arr (local.get \{fields}) (i32.const \{j})))\n",
              )
            }
          }
          cb.write_string("(br \{body_labels[i]})")
          block_cases[t] = Some(cb.to_string())
        }
      }
    }
  }
  if nconst > 0 {
    b.write_string("(if (ref.test (ref i31) \{s}) (then\n")
    self.switch(b, "(i31.get_s (ref.cast (ref i31) \{s}))", const_cases)
    b.write_string("))\n")
  }
  if nblock > 0 {
    let blk = self.temp("(ref null $block)")
    b.write_string("(local.set \{blk} (ref.cast (ref $block) \{s}))\n")
    b.write_string(
      "(local.set \{fields} (struct.get $block 1 (local.get \{blk})))\n",
    )
    self.switch(b, "(struct.get $block 0 (local.get \{blk}))", block_cases)
  } else {
    b.write_string("(unreachable)\n")
  }
  for br in bs {
    b.write_string(")\n")
    self.stmt(b, br.1, k)
    b.write_string("\n")
  }
}

// ---------------------------------------------------------------------------
// Closures

///|
fn sorted_fv(e : ML) -> Array[Int32] {
  fv_lam(e).iter().collect()
}

///|
/// Emits the function [fname] of [params] and [body], whose free variables
/// [fvs] are in the environment of its closure ([env_index]).
fn WMod::emit_function(
  self : WMod,
  fname : String,
  params : Array[LName],
  body : ML,
  env_vars : Array[(Int32, Int32)],
  known : Map[Int32, (String, Int32)],
) -> Unit {
  let c = new_fctx(self)
  for k, v in known {
    c.known[k] = v
  }
  let ar = params.length()
  let header = StringBuilder()
  header.write_string(
    "  (func \{fname} (type \{fn_type(ar)}) (param $self eqref)",
  )
  let prologue = StringBuilder()
  if ar <= max_direct {
    for p in params {
      c.params[p.luid] = true
      header.write_string(" (param \{lname_of_luid(p.luid)} eqref)")
    }
  } else {
    header.write_string(" (param $args (ref $arr))")
    for i, p in params {
      prologue.write_string(
        "(local.set \{c.lname(p)} (array.get $arr (local.get $args) (i32.const \{i})))\n",
      )
    }
  }
  header.write_string(" (result eqref)")
  if !env_vars.is_empty() {
    let env = c.temp("(ref null $arr)")
    prologue.write_string(
      "(local.set \{env} (struct.get \{cl_type(ar)} 2 (ref.cast (ref \{cl_type(ar)}) (local.get $self))))\n",
    )
    for p in env_vars {
      let (luid, idx) = p
      prologue.write_string(
        "(local.set \{c.lname({ lname: Anonymous, luid })} (array.get $arr (local.get \{env}) (i32.const \{idx})))\n",
      )
    }
  }
  let b = StringBuilder()
  c.stmt(b, body, Ret)
  self.funcs_text.write_string(header.to_string())
  self.funcs_text.write_string(c.decls())
  self.funcs_text.write_string("\n")
  self.funcs_text.write_string(prologue.to_string())
  self.funcs_text.write_string(b.to_string())
  self.funcs_text.write_string("\n(unreachable))\n")
}

///|
fn FCtx::known_of(
  self : FCtx,
  fvs : Array[Int32],
) -> Map[Int32, (String, Int32)] {
  let m = Map([])
  for v in fvs {
    if self.known.get(v) is Some(k) {
      m[v] = k
    }
  }
  m
}

///|
/// A closure of [params] and [body] (an [MLlam]).
fn FCtx::closure(
  self : FCtx,
  b : StringBuilder,
  params : Array[LName],
  body : ML,
) -> Unit {
  let fvs = sorted_fv(MLlam(params, body))
  let fname = self.m.fresh("lam")
  self.m.elems.push(fname)
  self.m.emit_function(
    fname,
    params,
    body,
    fvs.mapi((i, v) => (v, i)),
    self.known_of(fvs),
  )
  let ar = params.length()
  b.write_string(
    "(struct.new \{cl_type(ar)} (i32.const \{ar}) (ref.func \{fname}) ",
  )
  if fvs.is_empty() {
    b.write_string("(ref.null $arr))")
  } else {
    b.write_string("(array.new_fixed $arr \{fvs.length()}")
    for v in fvs {
      b.write_string(
        " (local.get \{self.lname({ lname: Anonymous, luid: v })})",
      )
    }
    b.write_string("))")
  }
}

///|
/// The closures of a [MLletrec], bound to their names.
fn FCtx::bind_rec(
  self : FCtx,
  b : StringBuilder,
  defs : Array[(LName, Array[LName], ML)],
) -> Unit {
  let names = Map::from_array(defs.map(d => (d.0.luid, true)))
  let fv_all : @sorted_set.SortedSet[Int32] = defs.fold(
    init=@sorted_set.SortedSet::empty(),
    (acc, d) => acc.union(fv_lam(MLlam(d.1, d.2))),
  )
  let fvs = fv_all.iter().filter(v => !names.contains(v)).collect()
  let m = fvs.length()
  let index : Map[Int32, Int32] = Map([])
  for i, v in fvs {
    index[v] = i
  }
  let fnames = defs.map(_ => self.m.fresh("rec"))
  for i, d in defs {
    index[d.0.luid] = m + i
    self.known[d.0.luid] = (fnames[i], d.1.length())
  }
  // the functions
  for i, d in defs {
    self.m.elems.push(fnames[i])
    let dfv = sorted_fv(MLlam(d.1, d.2))
    let known = self.known_of(dfv)
    self.m.emit_function(
      fnames[i],
      d.1,
      d.2,
      dfv.map(v => (v, index[v])),
      known,
    )
  }
  // the shared environment
  let env = self.temp("(ref null $arr)")
  b.write_string(
    "(local.set \{env} (array.new_default $arr (i32.const \{m + defs.length()})))\n",
  )
  for i, v in fvs {
    b.write_string(
      "(array.set $arr (local.get \{env}) (i32.const \{i}) (local.get \{self.lname({ lname: Anonymous, luid: v })}))\n",
    )
  }
  for i, d in defs {
    let ar = d.1.length()
    let x = self.lname(d.0)
    b.write_string(
      "(local.set \{x} (struct.new \{cl_type(ar)} (i32.const \{ar}) (ref.func \{fnames[i]}) (local.get \{env})))\n",
    )
    b.write_string(
      "(array.set $arr (local.get \{env}) (i32.const \{m + i}) (local.get \{x}))\n",
    )
  }
}

// ---------------------------------------------------------------------------
// Modules

///|
/// Universe-polymorphic inductives and axioms are functions of their
/// instance ([mk_ind_accu ind] is a partial application upstream).
fn eta_global(cenv_ctr : Ref[Int32], body : ML) -> ML {
  match body {
    MLprimitive(Mk_ind | Mk_const as p, [s]) => {
      cenv_ctr.val -= 1
      let u = { lname: Name("u"), luid: cenv_ctr.val, }
      MLlam([u], MLprimitive(p, [s, MLlocal(u)]))
    }
    _ => body
  }
}

///|
fn is_exported(g : GName) -> Bool {
  g is (Gconstant("", _) | Gind("", _) | Gproj("", _, _))
}

///|
/// The text of the module of [globals] (with the module's [symbols], which
/// may grow), the runtime included.
pub fn wat_of_globals(
  globals : Array[Global],
  symbols : Array[Symbol],
) -> String raise NativeError {
  wasm_error.val = None
  let m : WMod = {
    symbols,
    ginfo: {},
    imports: {},
    import_text: StringBuilder(),
    globals_text: StringBuilder(),
    funcs_text: StringBuilder(),
    elems: [],
    pool: {},
    pool_init: StringBuilder(),
    exports: {},
    data: [],
    counter: 0,
  }
  let ctr = Ref(-1000000)
  // 1. declare the globals
  // kind: 0 function, 1 value, 3 init action, 2 + 10 * k a cofix knot
  // (local -k)
  let items : Array[(GName, Array[LName], ML, Int32)] = []
  let decl_global = (g : GName) => {
    let v = m.fresh("g")
    let exp = if is_exported(g) {
      let name = export_name_of_gname(g)
      if m.exports.contains(name) {
        ""
      } else {
        m.exports[name] = true
        " (export \{wat_string(name)})"
      }
    } else {
      ""
    }
    m.globals_text.write_string(
      "  (global \{v}\{exp} (mut eqref) (ref.null eq))\n",
    )
    v
  }
  let seen_locals : Map[String, Bool] = Map([])
  for g in globals {
    // the code of a variable of the context ([compile_rel],
    // [compile_named]) is generated each time a function needs it: the
    // copies are identical (upstream's later OCaml definitions shadow the
    // earlier ones), keep the first
    if g is Glet(Grel(_) | Gnamed(_) as gn, _) {
      let k = string_of_gname(gn)
      if seen_locals.contains(k) {
        continue
      }
      seen_locals[k] = true
    }
    match g {
      Glet(Ginternal("_"), body) => items.push((Ginternal("_"), [], body, 3))
      Glet(gn, body) => {
        let body = eta_global(ctr, body)
        match body {
          MLlam(params, body) => {
            let v = decl_global(gn)
            let f = m.fresh("f")
            m.elems.push(f)
            m.ginfo[string_of_gname(gn)] = GIFun(f, v, params.length())
            items.push((gn, params, body, 0))
          }
          _ => {
            let v = decl_global(gn)
            m.ginfo[string_of_gname(gn)] = GIVal(v)
            items.push((gn, [], body, 1))
          }
        }
      }
      Gletcase(gn, params, annot, a, accu, bs) => {
        let v = decl_global(gn)
        let f = m.fresh("f")
        m.elems.push(f)
        m.ginfo[string_of_gname(gn)] = GIFun(f, v, params.length())
        items.push((gn, params, MLmatch(annot, a, accu, bs), 0))
      }
      Gtblnorm(gn, params, t) | Gtblfixtype(gn, params, t) => {
        let v = decl_global(gn)
        if params.is_empty() {
          m.ginfo[string_of_gname(gn)] = GIVal(v)
          items.push((gn, [], MLarray(t), 1))
        } else {
          let f = m.fresh("f")
          m.elems.push(f)
          m.ginfo[string_of_gname(gn)] = GIFun(f, v, params.length())
          items.push((gn, params, MLarray(t), 0))
        }
      }
      Gtblcofix(gn, params, s) => {
        let v = decl_global(gn)
        // the knot is a local variable of the code building it
        ctr.val -= 1
        let knot = { lname: Anonymous, luid: ctr.val, }
        if params.is_empty() {
          m.ginfo[string_of_gname(gn)] = GIVal(v)
        } else {
          let f = m.fresh("f")
          m.elems.push(f)
          m.ginfo[string_of_gname(gn)] = GIFun(f, v, params.length())
        }
        items.push((gn, params, MLarray(s), 2 + 10 * -knot.luid))
      }
      Gopen(_) | Gtype(_) | Gcomment(_) => ()
    }
  }
  // 2. the code
  let init = new_fctx(m)
  let init_b = StringBuilder()
  // closures of the global functions
  let init_clos = StringBuilder()
  for it in items {
    let (gn, params, body, kind) = it
    if kind == 0 || (kind >= 2 && !params.is_empty()) {
      match m.ginfo.get(string_of_gname(gn)) {
        Some(GIFun(f, v, ar)) => {
          init_clos.write_string(
            "    (global.set \{v} (struct.new \{cl_type(ar)} (i32.const \{ar}) (ref.func \{f}) (ref.null $arr)))\n",
          )
          if kind == 0 {
            m.emit_function(f, params, body, [], {})
          } else {
            m.emit_cofix_function(f, gn, params, body, kind / 10)
          }
        }
        _ => wasm_fail("function global")
      }
    }
  }
  for it in items {
    let (gn, _, body, kind) = it
    if kind == 1 {
      match m.ginfo.get(string_of_gname(gn)) {
        Some(GIVal(v)) => {
          init_b.write_string("(global.set \{v} ")
          init.expr(init_b, body)
          init_b.write_string(")\n")
        }
        _ => wasm_fail("value global")
      }
    } else if kind == 3 {
      init_b.write_string("(drop ")
      init.expr(init_b, body)
      init_b.write_string(")\n")
    } else if kind >= 2 {
      if m.ginfo.get(string_of_gname(gn)) is Some(GIVal(v)) {
        init_b.write_string("(global.set \{v} ")
        init.knot(init_b, gn, body, kind / 10)
        init_b.write_string(")\n")
      }
    }
  }
  // symbol values
  let sv = StringBuilder()
  for i, s in m.symbols {
    if s is SymbValue(v) {
      m.globals_text.write_string(
        "  (global $sv\{i} (mut eqref) (ref.null eq))\n",
      )
      sv.write_string("    (global.set $sv\{i} \{m.nvalue_code(v)})\n")
    }
  }
  // 3. the module
  let code = StringBuilder()
  code.write_string(m.globals_text.to_string())
  code.write_string(m.funcs_text.to_string())
  code.write_string("  (func $init (export \"init\")")
  code.write_string(init.decls())
  code.write_string("\n")
  code.write_string(init_clos.to_string())
  code.write_string(m.pool_init.to_string())
  code.write_string(sv.to_string())
  code.write_string(init_b.to_string())
  code.write_string("  )\n")
  let code = code.to_string()
  let out = StringBuilder()
  out.write_string(runtime_head())
  // the functions and result globals of the runtime module
  for f in used_runtime_funcs(code) {
    out.write_string(
      "  (import \"\{runtime_module_name}\" \"f_\{f}\" (func $\{f} \{runtime_sigs()[f]}))\n",
    )
  }
  for g in ["rt1", "rt2"] {
    out.write_string(
      "  (import \"\{runtime_module_name}\" \"g_\{g}\" (global $\{g} (mut eqref)))\n",
    )
  }
  out.write_string(m.import_text.to_string())
  // the symbols of the module are numbered from [sym_base]
  out.write_string("  (global $sym_base (mut i32) (i32.const 0))\n")
  out.write_string(
    "  (func (export \"rt_set_sym_base\") (param $b i32) (global.set $sym_base (local.get $b)))\n",
  )
  out.write_string(code)
  if !m.elems.is_empty() {
    out.write_string("  (elem declare func")
    for f in m.elems {
      out.write_string(" " + f)
    }
    out.write_string(")\n")
  }
  for i, d in m.data {
    out.write_string("  (data $d\{i} \{wat_bytes(d)})\n")
  }
  out.write_string(")\n")
  if wasm_error.val is Some(e) {
    raise NativeError(e)
  }
  out.to_string()
}

///|
/// The code building the array of a [Gtblcofix] (the closures of [s] refer
/// to the array through the global [gn], here the local [knot]).
fn FCtx::knot(
  self : FCtx,
  b : StringBuilder,
  gn : GName,
  body : ML,
  knot : Int32,
) -> Unit {
  let s = match body {
    MLarray(s) => s
    _ => {
      wasm_fail("knot")
      return
    }
  }
  let luid = -knot
  let x = self.lname({ lname: Anonymous, luid, })
  self.local_globals[string_of_gname(gn)] = luid
  b.write_string("(block (result eqref) ")
  b.write_string(
    "(local.set \{x} (array.new_default $arr (i32.const \{s.length()})))\n",
  )
  for i, e in s {
    b.write_string(
      "(array.set $arr (ref.cast (ref $arr) (local.get \{x})) (i32.const \{i}) ",
    )
    self.expr(b, rename_global(gn, luid, e))
    b.write_string(")\n")
  }
  b.write_string("(local.get \{x}))")
  self.local_globals.remove(string_of_gname(gn))
}

///|
/// Replaces the global [gn] by the local [luid] in [e].
fn rename_global(gn : GName, luid : Int32, e : ML) -> ML {
  let key = string_of_gname(gn)
  fn aux(e : ML) -> ML {
    match e {
      MLglobal(g) if string_of_gname(g) == key =>
        MLlocal({ lname: Anonymous, luid, })
      MLlocal(_)
      | MLglobal(_)
      | MLint(_)
      | MLuint(_)
      | MLfloat(_)
      | MLstring(_) => e
      MLprimitive(p, args) => MLprimitive(p, args.map(aux))
      MLlam(params, body) => MLlam(params, aux(body))
      MLletrec(defs, body) =>
        MLletrec(defs.map(d => (d.0, d.1, aux(d.2))), aux(body))
      MLlet(id, def, body) => MLlet(id, aux(def), aux(body))
      MLapp(f, args) => MLapp(aux(f), args.map(aux))
      MLif(t, b1, b2) => MLif(aux(t), aux(b1), aux(b2))
      MLmatch(annot, a, accu, bs) =>
        MLmatch(annot, aux(a), aux(accu), bs.map(b => (b.0, aux(b.1))))
      MLconstruct(prefix, c, tag, args) =>
        MLconstruct(prefix, c, tag, args.map(aux))
      MLsetref(s, l1) => MLsetref(s, aux(l1))
      MLsequence(l1, l2) => MLsequence(aux(l1), aux(l2))
      MLarray(arr) => MLarray(arr.map(aux))
      MLisaccu(s, ind, l) => MLisaccu(s, ind, aux(l))
    }
  }

  aux(e)
}

///|
/// The function building the array of a [Gtblcofix] with parameters.
fn WMod::emit_cofix_function(
  self : WMod,
  fname : String,
  gn : GName,
  params : Array[LName],
  body : ML,
  knot : Int32,
) -> Unit {
  let c = new_fctx(self)
  let ar = params.length()
  let header = StringBuilder()
  header.write_string(
    "  (func \{fname} (type \{fn_type(ar)}) (param $self eqref)",
  )
  let prologue = StringBuilder()
  if ar <= max_direct {
    for p in params {
      c.params[p.luid] = true
      header.write_string(" (param \{lname_of_luid(p.luid)} eqref)")
    }
  } else {
    header.write_string(" (param $args (ref $arr))")
    for i, p in params {
      prologue.write_string(
        "(local.set \{c.lname(p)} (array.get $arr (local.get $args) (i32.const \{i})))\n",
      )
    }
  }
  header.write_string(" (result eqref)")
  let b = StringBuilder()
  b.write_string("(return ")
  c.knot(b, gn, body, knot)
  b.write_string(")")
  self.funcs_text.write_string(header.to_string())
  self.funcs_text.write_string(c.decls())
  self.funcs_text.write_string("\n")
  self.funcs_text.write_string(prologue.to_string())
  self.funcs_text.write_string(b.to_string())
  self.funcs_text.write_string("\n)\n")
}

///|
let runtime_split : Ref[(String, String)?] = Ref(None)

///|
fn runtime_parts() -> (String, String) {
  match runtime_split.val {
    Some(p) => p
    None => {
      let marker = "  ;; @@imports\n"
      let (head, body) = match runtime_wat.find(marker) {
        Some(i) => {
          let j = i + marker.length()
          (runtime_wat[:j].to_owned(), runtime_wat[j:].to_owned())
        }
        None => abort("Nativewasm: runtime marker")
      }
      // drop the closing parenthesis of the module
      let body = match body.rev_find(")") {
        Some(k) => body[:k].to_owned()
        None => body
      }
      let p = (head, body)
      runtime_split.val = Some(p)
      p
    }
  }
}

///|
fn runtime_head() -> String {
  runtime_parts().0
}

///|
fn runtime_body() -> String {
  runtime_parts().1
}

///|
/// The name under which the runtime module is registered: the generated
/// modules import its functions (not upstream: there the runtime is the
/// OCaml library nativevalues, linked with each compiled file).
pub let runtime_module_name : String = "rocq_rt"

///|
let runtime_sigs_cache : Ref[Map[String, String]?] = Ref(None)

///|
fn runtime_sigs() -> Map[String, String] {
  match runtime_sigs_cache.val {
    Some(m) => m
    None => {
      let m = Map::from_array(runtime_funcs)
      runtime_sigs_cache.val = Some(m)
      m
    }
  }
}

///|
/// The functions of the runtime called by [code] (in order of first use).
fn used_runtime_funcs(code : String) -> Array[String] {
  let sigs = runtime_sigs()
  let seen : Map[String, Unit] = Map([])
  let res = []
  let pat = "call $"
  let mut start = 0
  while code[start:].find(pat) is Some(i) {
    let j = start + i + pat.length()
    let mut k = j
    while k < code.length() {
      let c = code[k]
      if c == ' ' || c == ')' || c == '\n' {
        break
      }
      k += 1
    }
    let name = code[j:k].to_owned()
    if sigs.contains(name) && !seen.contains(name) {
      seen[name] = ()
      res.push(name)
    }
    start = k
  }
  res
}

///|
/// The text of the runtime module: the runtime, exporting its functions
/// (as "f_<name>") and the result globals (as "g_rt1", "g_rt2").
pub fn runtime_module_wat() -> String {
  let out = StringBuilder()
  out.write_string(runtime_head())
  out.write_string(runtime_body())
  for f in runtime_funcs {
    out.write_string("  (export \"f_\{f.0}\" (func $\{f.0}))\n")
  }
  out.write_string("  (export \"g_rt1\" (global $rt1))\n")
  out.write_string("  (export \"g_rt2\" (global $rt2))\n")
  out.write_string(")\n")
  out.to_string()
}
