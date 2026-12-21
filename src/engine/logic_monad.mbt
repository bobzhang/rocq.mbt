// Port of engine/logic_monad.ml: the low-level monadic operations used by
// the tactic monad. The monad is divided into two layers: a non-logical
// layer (operations which are not backtracked in case of failure:
// input/output or persistent state) and a logical layer, which handles
// backtracking, proof manipulation, and any other effect which needs to
// backtrack.
//
// ENCODING OF THE BACKTRACKING MONAD
// ----------------------------------
// OCaml represents [('a, 'i, 'o, 'e) BackState.t] by the rank-2 record
//
//   { iolist : 'r. 'i -> ('e -> 'r) -> ('a -> 'o -> ('e -> 'r) -> 'r) -> 'r }
//
// i.e. the impredicative (double-continuation) encoding of the stream type
// given in the OCaml comments:
//
//   type 'a iolist' = Nil of exn | Cons of 'a * (exn -> 'a iolist')
//
// MoonBit has no rank-2 polymorphism, so we use that concrete stream
// directly: a [BackState[A, I, O, E]] maps an input state to a lazy stream
// [Stream[A, O, E]] of successes. Each success carries its value, its output
// state and a continuation [(E) -> Stream] producing the next successes when
// the consumer fails with an error of type [E]; the stream ends with
// [SNil(e)]. A single success, the common case, is [SOne(x, s)] (that is,
// [SCons(x, s, e => SNil(e))]), on which [bind] runs its continuation
// directly. The CPS operations translate as follows ([bind] is
// [concat_map], [plus] is concatenation, [split] is pattern matching):
//
//   return x       s => SOne(x, s)
//   m >>= f        s => concat_map over m(s), each (x, s') expanded by f(x)(s')
//   zero e         _ => SNil(e)
//   plus m1 m2     s => append(m1(s), e => m2(e)(s))
//   once m         keep the first success, followed by SNil
//   break f m      on the error e passed to a continuation, f(e) = Some(e')
//                  stops the stream with SNil(e')
//   split m        s => one success: Ok((x, e => reflect(rest(e)))) or Error(e)
//
// The public view of a stream ([run], [reflect], [Logical.run]) is the
// [list_view] of upstream, [ListView[(A, O), E]].
//
// The alternatives are computed lazily (only when a later failure asks for
// them) and the state is backtracked since every alternative restarts from
// the state captured in its closure, exactly as in the OCaml version.
// Exceptions that are not logical failures (OCaml exceptions escaping the
// continuations) are MoonBit errors raised by the stream functions: all the
// stream closures are [raise]-polymorphic ([... raise]).
//
// Other deviations:
// - [Exninfo.iexn] is just [Error]: the backtrace / info part is dropped.
// - [NonLogical.t] is a thunk [() -> A raise]; [NonLogical.timeout] and
//   [alloc_limit] cannot interrupt the computation (there is no timer or
//   allocation limit available): they run it to completion and always
//   report success. [NonLogical.read_line] is not ported (no portable
//   standard-input reading); [print_char] prints a line.
// - The functor [Logical(P)] becomes functions over the generic state
//   [LogicalState[R, W, S, U]] (reader / writer / state / update parts);
//   the monoid structure [P.wunit] / [P.wprod] / [P.uunit] is passed
//   explicitly as a [LogicalParam[W, U]] to [logical_put] and
//   [logical_run].

///|
/// Logic_monad.Exception: wraps the exceptions raised by the IO monad, so
/// that [catch] blocks only catch exceptions raised by the [raise] function
/// of the IO monad.
pub(all) suberror Exception {
  Exception(Error)
}

///|
/// Logic_monad.Tac_Timeout: signals abortion in [timeout] functions.
pub(all) suberror TacTimeout

///|
/// Logic_monad.TacticFailure: failure of a tactic by lack of successes.
pub(all) suberror TacticFailure {
  TacticFailure(Error)
}

///|
fn init_logic_monad() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      Exception(e) => Some(@lib.CErrors::print(e))
      TacticFailure(e) => Some(@lib.CErrors::print(e))
      _ => None
    }
  })
}

// Non-logical layer ---------------------------------------------------------------

///|
/// Logic_monad.NonLogical.t: a simple [unit -> 'a] (i/o) monad.
#valtype
struct NonLogical[A] {
  thunk : () -> A raise
}

///|
/// NonLogical.return
pub fn[A] NonLogical::return_(a : A) -> NonLogical[A] {
  { thunk: () => a, }
}

///|
/// NonLogical.(>>=)
pub fn[A, B] NonLogical::bind(
  a : NonLogical[A],
  k : (A) -> NonLogical[B] raise,
) -> NonLogical[B] {
  { thunk: () => (k((a.thunk)()).thunk)(), }
}

///|
/// NonLogical.(>>)
pub fn[A] NonLogical::seq(
  a : NonLogical[Unit],
  k : NonLogical[A],
) -> NonLogical[A] {
  {
    thunk: () => {
      (a.thunk)()
      (k.thunk)()
    },
  }
}

///|
/// NonLogical.map
pub fn[A, B] NonLogical::map(
  f : (A) -> B raise,
  a : NonLogical[A],
) -> NonLogical[B] {
  { thunk: () => f((a.thunk)()), }
}

///|
/// NonLogical.ignore
pub fn[A] NonLogical::ignore(a : NonLogical[A]) -> NonLogical[Unit] {
  { thunk: () => (a.thunk)() |> ignore, }
}

///|
/// NonLogical.ref
pub fn[A] NonLogical::ref_(a : A) -> NonLogical[Ref[A]] {
  { thunk: () => Ref(a), }
}

///|
/// NonLogical.(:=)
pub fn[A] NonLogical::assign(r : Ref[A], a : A) -> NonLogical[Unit] {
  { thunk: () => r.val = a, }
}

///|
/// NonLogical.(!)
pub fn[A] NonLogical::deref(r : Ref[A]) -> NonLogical[A] {
  { thunk: () => r.val, }
}

///|
/// NonLogical.raise: exceptions are wrapped with [Exception].
pub fn[A] NonLogical::raise_(e : Error) -> NonLogical[A] {
  { thunk: () => raise Exception(e), }
}

///|
/// NonLogical.catch: [try ... with ...] restricted to [Exception].
pub fn[A] NonLogical::catch_(
  s : NonLogical[A],
  h : (Error) -> NonLogical[A] raise,
) -> NonLogical[A] {
  {
    thunk: () => {
      (s.thunk)() catch {
        Exception(e) => (h(e).thunk)()
        e => raise e
      }
    },
  }
}

///|
/// NonLogical.print_char: there is no unbuffered character output in
/// MoonBit; the character is printed on its own line.
pub fn NonLogical::print_char(c : Char) -> NonLogical[Unit] {
  { thunk: () => println(c.to_string()), }
}

///|
/// NonLogical.timeout: [Control.timeout n t ()] (cooperative, see
/// src/lib/control.mbt).
pub fn[A] NonLogical::timeout(
  n : Double,
  t : NonLogical[A],
) -> NonLogical[Result[A, Unit]] {
  { thunk: () => @lib.Control::timeout(n, t.thunk), }
}

///|
/// NonLogical.alloc_limit: no allocation accounting; the computation runs
/// to completion and reports 0 kilowords.
pub fn[A] NonLogical::alloc_limit(
  _n : Int64,
  t : NonLogical[A],
) -> NonLogical[Result[(A, Int64), Unit]] {
  { thunk: () => Ok(((t.thunk)(), 0L)), }
}

///|
/// NonLogical.make: noncritical exceptions raised by [f] are wrapped in
/// [Exception].
pub fn[A] NonLogical::make(f : () -> A raise) -> NonLogical[A] {
  {
    thunk: () => {
      f() catch {
        e =>
          if @lib.CErrors::noncritical(e) {
            raise Exception(e)
          } else {
            raise e
          }
      }
    },
  }
}

///|
/// NonLogical.print_debug
pub fn NonLogical::print_debug(s : @lib.Pp) -> NonLogical[Unit] {
  NonLogical::make(() => @lib.Feedback::msg_debug(s))
}

///|
/// NonLogical.print_info
pub fn NonLogical::print_info(s : @lib.Pp) -> NonLogical[Unit] {
  NonLogical::make(() => @lib.Feedback::msg_info(s))
}

///|
/// NonLogical.print_notice
pub fn NonLogical::print_notice(s : @lib.Pp) -> NonLogical[Unit] {
  NonLogical::make(() => @lib.Feedback::msg_notice(s))
}

///|
/// NonLogical.run: unwraps [Exception].
pub fn[A] NonLogical::run(x : NonLogical[A]) -> A raise {
  (x.thunk)() catch {
    Exception(e) => raise e
    e => raise e
  }
}

// Logical layer ---------------------------------------------------------------------
//
// The logical monad is a backtracking monad on top of which is layered a
// state monad; the state is backtracked on failure. Writing (+) for
// [plus] and (>>=) for bind, we require:
//   x+(y+z) = (x+y)+z    zero+x = x    x+zero = x
//   (x+y)>>=k = (x>>=k)+(y>>=k)

///|
/// Logic_monad.list_view: a view of the logical monad as a lazy list of
/// successes ending with an error.
pub(all) enum ListView[A, E] {
  Nil(E)
  Cons(A, (E) -> ListView[A, E] raise)
}

///|
/// The lazy stream of the successes of a computation, each with its output
/// state (see the encoding notes at the top of the file).
enum Stream[A, O, E] {
  SNil(E)
  /// [SCons(x, s, e => SNil(e))]
  SOne(A, O)
  SCons(A, O, (E) -> Stream[A, O, E] raise)
}

///|
/// Logic_monad.BackState.t: see the encoding notes at the top of the file.
#valtype
pub struct BackState[A, I, O, E] {
  priv iolist : (I) -> Stream[A, O, E] raise
}

///|
/// Concatenation of a stream with the stream produced from its final error.
fn[A, O, E] s_append(
  l : Stream[A, O, E],
  k : (E) -> Stream[A, O, E] raise,
) -> Stream[A, O, E] raise {
  match l {
    SNil(e) => k(e)
    SOne(x, s) => SCons(x, s, k)
    SCons(x, s, next) => SCons(x, s, e => s_append(next(e), k))
  }
}

///|
/// [f] applied to the values of a stream.
fn[A, B, O, E] s_map(
  l : Stream[A, O, E],
  f : (A) -> B raise,
) -> Stream[B, O, E] raise {
  match l {
    SNil(e) => SNil(e)
    SOne(x, s) => SOne(f(x), s)
    SCons(x, s, next) => SCons(f(x), s, e => s_map(next(e), f))
  }
}

///|
/// [f] applied to the output states of a stream.
fn[A, O1, O2, E] s_map_state(
  l : Stream[A, O1, E],
  f : (O1) -> O2 raise,
) -> Stream[A, O2, E] raise {
  match l {
    SNil(e) => SNil(e)
    SOne(x, s) => SOne(x, f(s))
    SCons(x, s, next) => SCons(x, f(s), e => s_map_state(next(e), f))
  }
}

///|
/// The public view of a stream, each success mapped by [f].
fn[A, O, B, E] s_to_view(
  l : Stream[A, O, E],
  f : (A, O) -> B raise,
) -> ListView[B, E] raise {
  match l {
    SNil(e) => Nil(e)
    SOne(x, s) => Cons(f(x, s), e => Nil(e))
    SCons(x, s, next) => Cons(f(x, s), e => s_to_view(next(e), f))
  }
}

///|
/// The stream of a public view.
fn[A, O, E] s_of_view(l : ListView[(A, O), E]) -> Stream[A, O, E] {
  match l {
    Nil(e) => SNil(e)
    Cons((x, s), next) => SCons(x, s, e => s_of_view(next(e)))
  }
}

///|
/// BackState.return
pub fn[A, S, E] BackState::return_(x : A) -> BackState[A, S, S, E] {
  { iolist: s => SOne(x, s), }
}

///|
/// BackState.(>>=)
pub fn[A, B, I, M, O, E] BackState::bind(
  m : BackState[A, I, M, E],
  f : (A) -> BackState[B, M, O, E] raise,
) -> BackState[B, I, O, E] {
  {
    iolist: s => {
      fn go(l : Stream[A, M, E]) -> Stream[B, O, E] raise {
        match l {
          SNil(e) => SNil(e)
          // [s_append(l, e => SNil(e))] is [l]
          SOne(x, s) => (f(x).iolist)(s)
          SCons(x, s, next) => s_append((f(x).iolist)(s), e => go(next(e)))
        }
      }

      go((m.iolist)(s))
    },
  }
}

///|
/// BackState.(>>)
pub fn[B, I, M, O, E] BackState::seq(
  m : BackState[Unit, I, M, E],
  f : BackState[B, M, O, E],
) -> BackState[B, I, O, E] {
  BackState::bind(m, _ => f)
}

///|
/// BackState.map
pub fn[A, B, I, O, E] BackState::map(
  f : (A) -> B raise,
  m : BackState[A, I, O, E],
) -> BackState[B, I, O, E] {
  { iolist: s => s_map((m.iolist)(s), f), }
}

///|
/// BackState.zero
pub fn[A, I, O, E] BackState::zero(e : E) -> BackState[A, I, O, E] {
  { iolist: _ => SNil(e), }
}

///|
/// BackState.plus
pub fn[A, I, O, E] BackState::plus(
  m1 : BackState[A, I, O, E],
  m2 : (E) -> BackState[A, I, O, E] raise,
) -> BackState[A, I, O, E] {
  { iolist: s => s_append((m1.iolist)(s), e => (m2(e).iolist)(s)), }
}

///|
/// BackState.ignore
pub fn[A, I, O, E] BackState::ignore(
  m : BackState[A, I, O, E],
) -> BackState[Unit, I, O, E] {
  BackState::map(_ => (), m)
}

///|
/// BackState.lift
pub fn[A, S, E] BackState::lift(m : NonLogical[A]) -> BackState[A, S, S, E] {
  { iolist: s => SOne((m.thunk)(), s), }
}

///|
/// BackState.get
pub fn[S, E] BackState::get() -> BackState[S, S, S, E] {
  { iolist: s => SOne(s, s), }
}

///|
/// BackState.set
pub fn[I, O, E] BackState::set(s : O) -> BackState[Unit, I, O, E] {
  { iolist: _ => SOne((), s), }
}

///|
/// BackState.modify
pub fn[I, O, E] BackState::modify(
  f : (I) -> O raise,
) -> BackState[Unit, I, O, E] {
  { iolist: s => SOne((), f(s)), }
}

///|
/// BackState.interleave: exception manipulation.
pub fn[A, I, O, E1, E2] BackState::interleave(
  src : (E1) -> E2,
  dst : (E2) -> E1,
  m : BackState[A, I, O, E1],
) -> BackState[A, I, O, E2] {
  fn go(l : Stream[A, O, E1]) -> Stream[A, O, E2] {
    match l {
      SNil(e1) => SNil(src(e1))
      SOne(x, s) => SCons(x, s, e2 => SNil(src(dst(e2))))
      SCons(x, s, next) => SCons(x, s, e2 => go(next(dst(e2))))
    }
  }

  { iolist: s => go((m.iolist)(s)), }
}

///|
/// BackState.once: keeps only the first success.
pub fn[A, I, O, E] BackState::once(
  m : BackState[A, I, O, E],
) -> BackState[A, I, O, E] {
  {
    iolist: s => {
      match (m.iolist)(s) {
        SNil(e) => SNil(e)
        SOne(x, s) | SCons(x, s, _) => SOne(x, s)
      }
    },
  }
}

///|
/// BackState.break: stops the stream of successes as soon as [f] returns
/// [Some(e)] on the error passed to the continuation.
pub fn[A, I, O, E] BackState::break_(
  f : (E) -> E? raise,
  m : BackState[A, I, O, E],
) -> BackState[A, I, O, E] {
  fn go(l : Stream[A, O, E]) -> Stream[A, O, E] {
    match l {
      SNil(e) => SNil(e)
      SOne(x, s) => SCons(x, s, e => SNil(f(e).unwrap_or(e)))
      SCons(x, s, next) =>
        SCons(x, s, e => {
          match f(e) {
            None => go(next(e))
            Some(e) => SNil(e)
          }
        })
    }
  }

  { iolist: s => go((m.iolist)(s)), }
}

///|
/// BackState.reflect: the stream [m] as a computation (ignoring its input
/// state).
pub fn[A, I, O, E] BackState::reflect(
  m : ListView[(A, O), E],
) -> BackState[A, I, O, E] {
  let m = s_of_view(m)
  { iolist: _ => m, }
}

///|
/// BackState.run
pub fn[A, I, O, E] BackState::run(
  m : BackState[A, I, O, E],
  s : I,
) -> ListView[(A, O), E] raise {
  s_to_view((m.iolist)(s), (x, s) => (x, s))
}

///|
/// BackState.split: the first success and the remaining computation, or
/// the error.
pub fn[A, S, E] BackState::split(
  m : BackState[A, S, S, E],
) -> BackState[Result[(A, (E) -> BackState[A, S, S, E] raise), E], S, S, E] {
  {
    iolist: s => {
      match (m.iolist)(s) {
        SNil(e) => SOne(Err(e), s)
        SOne(x, s2) => {
          let k : (E) -> BackState[A, S, S, E] raise = e => {
            iolist: _ => SNil(e),
          }
          SOne(Ok((x, k)), s2)
        }
        SCons(x, s2, l) => {
          // [reflect (l e)]: the rest of the stream is computed when the
          // continuation is called
          let k : (E) -> BackState[A, S, S, E] raise = e => {
            let rest = l(e)
            { iolist: _ => rest, }
          }
          SOne(Ok((x, k)), s2)
        }
      }
    },
  }
}

// Logical(P) --------------------------------------------------------------------------

///|
/// Logic_monad.Param, minus the types: [w] must be a monoid and [u]
/// pointed.
pub struct LogicalParam[W, U] {
  wunit : W
  wprod : (W, W) -> W
  uunit : U
}

///|
/// Logic_monad.Logical.Unsafe.state: environment (read only), update,
/// writer and state coded as a single state.
pub struct LogicalState[R, W, S, U] {
  rstate : R
  ustate : U
  wstate : W
  sstate : S
}

///|
/// Logic_monad.Logical.t
pub type Logical[A, R, W, S, U] = BackState[
  A,
  LogicalState[R, W, S, U],
  LogicalState[R, W, S, U],
  Error,
]

///|
/// Logic_monad.Logical.reified
pub type Reified[A] = ListView[A, Error]

///|
/// Logical.get (the [s] part of the state)
pub fn[R, W, S, U] logical_get() -> Logical[S, R, W, S, U] {
  { iolist: s => SOne(s.sstate, s), }
}

///|
/// Logical.set
pub fn[R, W, S, U] logical_set(sstate : S) -> Logical[Unit, R, W, S, U] {
  { iolist: s => SOne((), { ..s, sstate, }), }
}

///|
/// Logical.modify
pub fn[R, W, S, U] logical_modify(
  f : (S) -> S raise,
) -> Logical[Unit, R, W, S, U] {
  { iolist: s => SOne((), { ..s, sstate: f(s.sstate), }), }
}

///|
/// Logical.current (the read-only part)
pub fn[R, W, S, U] logical_current() -> Logical[R, R, W, S, U] {
  { iolist: s => SOne(s.rstate, s), }
}

///|
/// Logical.local: runs [m] with the read-only part [e].
pub fn[A, R, W, S, U] logical_local(
  e : R,
  m : Logical[A, R, W, S, U],
) -> Logical[A, R, W, S, U] {
  {
    iolist: s => {
      s_map_state((m.iolist)({ ..s, rstate: e, }), s2 => {
        ..s2,
        rstate: s.rstate,
      })
    },
  }
}

///|
/// Logical.put (writer)
pub fn[R, W, S, U] logical_put(
  param : LogicalParam[W, U],
  w : W,
) -> Logical[Unit, R, W, S, U] {
  { iolist: s => SOne((), { ..s, wstate: (param.wprod)(s.wstate, w), }), }
}

///|
/// Logical.update
pub fn[R, W, S, U] logical_update(
  f : (U) -> U raise,
) -> Logical[Unit, R, W, S, U] {
  { iolist: s => SOne((), { ..s, ustate: f(s.ustate), }), }
}

///|
/// Logical.run: the successes [(x, s, w, u)] of [m] run with reader [r]
/// and state [s].
pub fn[A, R, W, S, U] logical_run(
  param : LogicalParam[W, U],
  m : Logical[A, R, W, S, U],
  r : R,
  s : S,
) -> ListView[(A, S, W, U), Error] raise {
  let s = { wstate: param.wunit, ustate: param.uunit, rstate: r, sstate: s, }
  s_to_view((m.iolist)(s), (x, s) => (x, s.sstate, s.wstate, s.ustate))
}

///|
/// Logical.Unsafe.make
pub fn[A, R, W, S, U] logical_unsafe_make(
  m : BackState[A, LogicalState[R, W, S, U], LogicalState[R, W, S, U], Error],
) -> Logical[A, R, W, S, U] {
  m
}

///|
/// Logical.Unsafe.repr
pub fn[A, R, W, S, U] logical_unsafe_repr(
  m : Logical[A, R, W, S, U],
) -> BackState[A, LogicalState[R, W, S, U], LogicalState[R, W, S, U], Error] {
  m
}
