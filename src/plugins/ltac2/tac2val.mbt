// Port of plugins/ltac2/tac2val.ml: Ltac2 values and closures.
//
// Deviations:
// * [valexpr]'s [ValStr of Bytes.t] is [ValStr(FixedArray[Byte])] (OCaml's
//   mutable [Bytes.t]); [ValExt : 'a Tac2dyn.Val.tag * 'a] is
//   [ValExt(@clib.Dyn)] (the tag is the [Dyn]'s, see tac2dyn.mbt).
// * [closure = MLTactic : (valexpr, 'v) arity0 * frame option * 'v] (a
//   curried OCaml function whose arity is a GADT) is [Closure], an n-ary
//   function [f] applied to exactly [arity] arguments. [apply] keeps the
//   semantics of the curried version: under-application builds a closure
//   waiting for the remaining arguments (with the same frame), and
//   over-application applies the result of the full application to the
//   remaining arguments. The difference is that a partial application
//   does not run [f] (upstream it runs the partial OCaml application,
//   which the interface requires to be pure, see [mk_closure]).
//   ['v arity] is the number of arguments ([arity_one] is 1,
//   [arity_suc a] is [a + 1]); [purify_closure] delays the call of [f]
//   into the tactic.
// * [f] may raise (an OCaml exception raised while building the tactic);
//   [apply] then raises it.
// * The anomalies of [Valexpr] and the [assert false] of [to_closure]
//   abort.

///|
/// [tag]
pub type Tag = Int32

///|
/// [valexpr]
pub(all) enum Valexpr {
  /// Immediate integers
  ValInt(Int32)
  /// Structured blocks
  ValBlk(Int32, Array[Valexpr])
  /// Strings
  ValStr(FixedArray[Byte])
  /// Closures
  ValCls(Closure)
  /// Open constructors
  ValOpn(@kernel.KerName, Array[Valexpr])
  /// Arbitrary data
  ValExt(@clib.Dyn)
}

///|
/// [closure]: an ML function of [arity] arguments, possibly annotated with
/// a frame for backtraces.
struct Closure {
  arity : Int32
  frame : Frame?
  f : (Array[Valexpr]) -> @engine.Tactic[Valexpr] raise
}

///|
/// ['a arity]: the number of arguments of a closure.
pub type Arity = Int32

///|
/// [arity_one]
pub let arity_one : Int32 = 1

///|
/// [arity_suc a]
pub fn arity_suc(a : Int32) -> Int32 {
  a + 1
}

///|
/// [mk_closure arity f]: [f] receives exactly [arity] arguments. The
/// function should not have effects before returning its tactic (use
/// [purify_closure] otherwise).
pub fn mk_closure(
  arity : Int32,
  f : (Array[Valexpr]) -> @engine.Tactic[Valexpr] raise,
) -> Closure {
  guard arity > 0 else { abort("Tac2val.mk_closure: arity must be positive") }
  { arity, frame: None, f, }
}

///|
/// [mk_closure_val arity f]: composition of [mk_closure] and [ValCls].
pub fn mk_closure_val(
  arity : Int32,
  f : (Array[Valexpr]) -> @engine.Tactic[Valexpr] raise,
) -> Valexpr {
  ValCls(mk_closure(arity, f))
}

///|
/// The arity of a closure.
pub fn Closure::arity(self : Closure) -> Int32 {
  self.arity
}

///|
/// [Valexpr.is_int]
pub fn Valexpr::is_int(self : Valexpr) -> Bool {
  match self {
    ValInt(_) => true
    ValBlk(_) | ValStr(_) | ValCls(_) | ValOpn(_) | ValExt(_) => false
  }
}

///|
/// [Valexpr.tag]
pub fn Valexpr::tag(self : Valexpr) -> Int32 {
  match self {
    ValBlk(n, _) => n
    _ => abort("Anomaly: Unexpected value shape")
  }
}

///|
/// [Valexpr.field]
pub fn Valexpr::field(self : Valexpr, n : Int32) -> Valexpr {
  match self {
    ValBlk(_, v) => v[n]
    _ => abort("Anomaly: Unexpected value shape")
  }
}

///|
/// [Valexpr.set_field]
pub fn Valexpr::set_field(self : Valexpr, n : Int32, w : Valexpr) -> Unit {
  match self {
    ValBlk(_, v) => v[n] = w
    _ => abort("Anomaly: Unexpected value shape")
  }
}

///|
/// [Valexpr.make_block]
pub fn Valexpr::make_block(tag : Int32, v : Array[Valexpr]) -> Valexpr {
  ValBlk(tag, v)
}

///|
/// [Valexpr.make_int]
pub fn Valexpr::make_int(n : Int32) -> Valexpr {
  ValInt(n)
}

///|
/// [to_closure]
pub fn to_closure(v : Valexpr) -> Closure {
  match v {
    ValCls(cls) => cls
    _ => abort("Tac2val.to_closure: not a closure")
  }
}

///|
fn[A] t2val_wrap(fr : Frame?, tac : @engine.Tactic[A]) -> @engine.Tactic[A] {
  match fr {
    None => tac
    Some(fr) => with_frame(fr, tac)
  }
}

///|
/// [apply cls args]: given a closure, apply it to some arguments. Handling
/// of argument mismatches is done automatically, i.e. in case of over or
/// under-application.
pub fn apply(
  cls : Closure,
  args : @list.List[Valexpr],
) -> @engine.Tactic[Valexpr] raise {
  t2val_apply(cls, args.to_array())
}

///|
fn t2val_apply(
  cls : Closure,
  args : Array[Valexpr],
) -> @engine.Tactic[Valexpr] raise {
  let n = args.length()
  if n == 0 {
    @engine.tcl_unit(ValCls(cls))
  } else if n < cls.arity {
    let f = cls.f
    let rest = cls.arity - n
    @engine.tcl_unit(
      ValCls({
        arity: rest,
        frame: cls.frame,
        f: more => {
          let all = args.copy()
          all.append(more)
          f(all)
        },
      }),
    )
  } else if n == cls.arity {
    t2val_wrap(cls.frame, (cls.f)(args))
  } else {
    let first = args[0:cls.arity].to_owned()
    let rest = args[cls.arity:].to_owned()
    @engine.tcl_bind(t2val_wrap(cls.frame, (cls.f)(first)), f => {
      t2val_apply(to_closure(f), rest)
    })
  }
}

///|
/// [apply_val v args]: composition of [to_closure] and [apply].
pub fn apply_val(
  v : Valexpr,
  args : @list.List[Valexpr],
) -> @engine.Tactic[Valexpr] raise {
  apply(to_closure(v), args)
}

///|
/// [abstract n f]: turn a fixed-arity function into a closure. The inner
/// function is guaranteed to be applied to a list whose size is [n].
pub fn abstract_(
  n : Int32,
  f : (@list.List[Valexpr]) -> @engine.Tactic[Valexpr] raise,
) -> Closure {
  guard n > 0 else { abort("Tac2val.abstract: assertion failed") }
  { arity: n, frame: None, f: args => f(@list.List::from_array(args)), }
}

///|
/// [annotate_closure fr cls]: the closure must not be already annotated.
pub fn annotate_closure(fr : Frame, cls : Closure) -> Closure {
  guard cls.frame is None else {
    abort("Tac2val.annotate_closure: assertion failed")
  }
  { ..cls, frame: Some(fr), }
}

///|
/// [purify_closure arity f]: wraps the applications of [f] so that they
/// happen when the tactic runs.
pub fn purify_closure(
  _arity : Int32,
  f : (Array[Valexpr]) -> @engine.Tactic[Valexpr] raise,
) -> (Array[Valexpr]) -> @engine.Tactic[Valexpr] raise {
  args => @engine.tcl_bind(@engine.tcl_unit(()), _ => f(args))
}
