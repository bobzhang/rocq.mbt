// Port of plugins/ltac2/tac2externals.ml: interface for defining external
// tactics via a high-level spec.
//
// Deviations:
// * [('v, 'f) spec] (two levels of GADTs) is [Spec[F]]: the number of
//   closure arguments, and the function that applies the OCaml value ['f]
//   to the Ltac2 arguments and runs the terminal specification ([T], [V],
//   [E] or [G]); ['v] (the type of the resulting Ltac2 closure) is only
//   its arity. The value of a pure specification without arguments
//   ([S (V tr)]) is kept for [define].
// * The OCaml operators are named functions: [(@->)] is [arrow],
//   [(@-->)] is [arrow_conv]; the primed variants [tac'], [ret'], [eret'],
//   [gret'] are [tac_conv], [ret_conv], [eret_conv], [gret_conv].
// * The functions ['f] are curried MoonBit closures that may raise:
//   [arrow(r, s) : Spec[(A) -> F raise]]; they are applied when the
//   closure is fully applied, inside the tactic ([purify_closure]), as
//   upstream.
// * The [Invalid_argument] of [define] (a specification that is not
//   pure) aborts: [define] runs at initialisation.

///|
/// [('v, 'f) spec]
struct Spec[F] {
  nargs : Int32
  run : (F, Array[Valexpr], Int32) -> @engine.Tactic[Valexpr] raise
  value : ((F) -> Valexpr)?
}

///|
/// [tac r]: the specification of a tactic whose return type is specified
/// (and converted into an Ltac2 value) via [r].
pub fn[R] tac(r : FfiRepr[R]) -> Spec[@engine.Tactic[R]] {
  tac_conv(r.r_of)
}

///|
/// [tac' tr]: [tac] with only a conversion function.
pub fn[R] tac_conv(tr : (R) -> Valexpr) -> Spec[@engine.Tactic[R]] {
  {
    nargs: 0,
    run: (f, _, _) => @engine.tcl_bind(f, v => @engine.tcl_unit(tr(v))),
    value: None,
  }
}

///|
/// [ret r]: the specification of a pure tactic whose return type is given
/// by [r].
pub fn[R] ret(r : FfiRepr[R]) -> Spec[R] {
  ret_conv(r.r_of)
}

///|
/// [ret' tr]
pub fn[R] ret_conv(tr : (R) -> Valexpr) -> Spec[R] {
  {
    nargs: 0,
    run: (f, _, _) => @engine.tcl_unit(tr(f)),
    value: Some(f => tr(f)),
  }
}

///|
/// [eret r]: [ret] for values computed from [env] and [sigma] (from
/// [tclENV] and [tclEVARMAP]).
pub fn[R] eret(
  r : FfiRepr[R],
) -> Spec[(@kernel.Env, @engine.EvarMap) -> R raise] {
  eret_conv(r.r_of)
}

///|
/// [eret' tr]
pub fn[R] eret_conv(
  tr : (R) -> Valexpr,
) -> Spec[(@kernel.Env, @engine.EvarMap) -> R raise] {
  {
    nargs: 0,
    run: (f, _, _) => {
      @engine.tcl_bind(@engine.tcl_env(), e => {
        @engine.tcl_bind(@engine.tcl_evarmap(), s => {
          @engine.tcl_unit(tr(f(e, s)))
        })
      })
    },
    value: None,
  }
}

///|
/// [gret r]: [ret] for values computed from the current goal (fatal error
/// when there is not exactly one goal in focus, [Goal.enter_one]).
pub fn[R] gret(r : FfiRepr[R]) -> Spec[(@engine.Goal) -> R raise] {
  gret_conv(r.r_of)
}

///|
/// [gret' tr]
pub fn[R] gret_conv(tr : (R) -> Valexpr) -> Spec[(@engine.Goal) -> R raise] {
  {
    nargs: 0,
    run: (f, _, _) => @engine.Goal::enter_one(g => @engine.tcl_unit(tr(f(g)))),
    value: None,
  }
}

///|
/// [r @-> s]: extends [s] with a closure argument converted from an Ltac2
/// value via [r].
pub fn[A, F] arrow(r : FfiRepr[A], s : Spec[F]) -> Spec[(A) -> F raise] {
  arrow_conv(r.r_to, s)
}

///|
/// [of_v @--> s]
pub fn[A, F] arrow_conv(
  of_v : (Valexpr) -> A,
  s : Spec[F],
) -> Spec[(A) -> F raise] {
  let run = s.run
  {
    nargs: s.nargs + 1,
    run: (f, args, i) => run(f(of_v(args[i])), args, i + 1),
    value: None,
  }
}

///|
/// [define tac s f]: defines the external tactic [tac] by interpreting [f]
/// with the specification [s].
pub fn[F] define_(n : MlTacticName, s : Spec[F], f : F) -> Unit {
  let v = if s.nargs == 0 {
    match s.value {
      Some(tr) => tr(f)
      None => abort("Tac2def.define: not a pure value")
    }
  } else {
    let run = s.run
    let v = purify_closure(s.nargs, args => run(f, args, 0))
    of_closure(mk_closure(s.nargs, v))
  }
  define_primitive(n, v)
}
