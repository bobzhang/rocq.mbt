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
// [ListView[(A, O), E]] of successes. Each success carries its output state
// and a continuation [(E) -> ListView] producing the next successes when
// the consumer fails with an error of type [E]; the stream ends with
// [Nil(e)]. The CPS operations translate as follows ([bind] is
// [concat_map], [plus] is concatenation, [split] is pattern matching):
//
//   return x       s => Cons((x, s), e => Nil(e))
//   m >>= f        s => concat_map over m(s), each (x, s') expanded by f(x)(s')
//   zero e         _ => Nil(e)
//   plus m1 m2     s => append(m1(s), e => m2(e)(s))
//   once m         keep the first Cons, followed by Nil
//   break f m      on the error e passed to a continuation, f(e) = Some(e')
//                  stops the stream with Nil(e')
//   split m        s => one success: Ok((x, e => reflect(rest(e)))) or Error(e)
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
/// Logic_monad.BackState.t: see the encoding notes at the top of the file.
pub struct BackState[A, I, O, E] {
  iolist : (I) -> ListView[(A, O), E] raise
}

///|
/// Concatenation of a stream with the stream produced from its final error.
fn[A, E] lv_append(
  l : ListView[A, E],
  k : (E) -> ListView[A, E] raise,
) -> ListView[A, E] raise {
  match l {
    Nil(e) => k(e)
    Cons(x, next) => Cons(x, e => lv_append(next(e), k))
  }
}

///|
fn[A, B, E] lv_map(
  l : ListView[A, E],
  f : (A) -> B raise,
) -> ListView[B, E] raise {
  match l {
    Nil(e) => Nil(e)
    Cons(x, next) => Cons(f(x), e => lv_map(next(e), f))
  }
}

///|
/// BackState.return
pub fn[A, S, E] BackState::return_(x : A) -> BackState[A, S, S, E] {
  { iolist: s => Cons((x, s), e => Nil(e)), }
}

///|
/// BackState.(>>=)
pub fn[A, B, I, M, O, E] BackState::bind(
  m : BackState[A, I, M, E],
  f : (A) -> BackState[B, M, O, E] raise,
) -> BackState[B, I, O, E] {
  {
    iolist: s => {
      fn go(l : ListView[(A, M), E]) -> ListView[(B, O), E] raise {
        match l {
          Nil(e) => Nil(e)
          Cons((x, s), next) => lv_append((f(x).iolist)(s), e => go(next(e)))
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
  { iolist: s => lv_map((m.iolist)(s), p => (f(p.0), p.1)), }
}

///|
/// BackState.zero
pub fn[A, I, O, E] BackState::zero(e : E) -> BackState[A, I, O, E] {
  { iolist: _ => Nil(e), }
}

///|
/// BackState.plus
pub fn[A, I, O, E] BackState::plus(
  m1 : BackState[A, I, O, E],
  m2 : (E) -> BackState[A, I, O, E] raise,
) -> BackState[A, I, O, E] {
  { iolist: s => lv_append((m1.iolist)(s), e => (m2(e).iolist)(s)), }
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
  { iolist: s => Cons(((m.thunk)(), s), e => Nil(e)), }
}

///|
/// BackState.get
pub fn[S, E] BackState::get() -> BackState[S, S, S, E] {
  { iolist: s => Cons((s, s), e => Nil(e)), }
}

///|
/// BackState.set
pub fn[I, O, E] BackState::set(s : O) -> BackState[Unit, I, O, E] {
  { iolist: _ => Cons(((), s), e => Nil(e)), }
}

///|
/// BackState.modify
pub fn[I, O, E] BackState::modify(
  f : (I) -> O raise,
) -> BackState[Unit, I, O, E] {
  { iolist: s => Cons(((), f(s)), e => Nil(e)), }
}

///|
/// BackState.interleave: exception manipulation.
pub fn[A, I, O, E1, E2] BackState::interleave(
  src : (E1) -> E2,
  dst : (E2) -> E1,
  m : BackState[A, I, O, E1],
) -> BackState[A, I, O, E2] {
  fn go(l : ListView[(A, O), E1]) -> ListView[(A, O), E2] {
    match l {
      Nil(e1) => Nil(src(e1))
      Cons(x, next) => Cons(x, e2 => go(next(dst(e2))))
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
        Nil(e) => Nil(e)
        Cons(x, _) => Cons(x, e => Nil(e))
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
  fn go(l : ListView[(A, O), E]) -> ListView[(A, O), E] {
    match l {
      Nil(e) => Nil(e)
      Cons(x, next) =>
        Cons(x, e => {
          match f(e) {
            None => go(next(e))
            Some(e) => Nil(e)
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
  { iolist: _ => m, }
}

///|
/// BackState.run
pub fn[A, I, O, E] BackState::run(
  m : BackState[A, I, O, E],
  s : I,
) -> ListView[(A, O), E] raise {
  (m.iolist)(s)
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
        Nil(e) => Cons((Err(e), s), e => Nil(e))
        Cons((x, s2), l) => {
          let k = (e : E) => BackState::reflect(l(e))
          Cons((Ok((x, k)), s2), e => Nil(e))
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
  { iolist: s => Cons((s.sstate, s), e => Nil(e)), }
}

///|
/// Logical.set
pub fn[R, W, S, U] logical_set(sstate : S) -> Logical[Unit, R, W, S, U] {
  { iolist: s => Cons(((), { ..s, sstate, }), e => Nil(e)), }
}

///|
/// Logical.modify
pub fn[R, W, S, U] logical_modify(
  f : (S) -> S raise,
) -> Logical[Unit, R, W, S, U] {
  { iolist: s => Cons(((), { ..s, sstate: f(s.sstate), }), e => Nil(e)), }
}

///|
/// Logical.current (the read-only part)
pub fn[R, W, S, U] logical_current() -> Logical[R, R, W, S, U] {
  { iolist: s => Cons((s.rstate, s), e => Nil(e)), }
}

///|
/// Logical.local: runs [m] with the read-only part [e].
pub fn[A, R, W, S, U] logical_local(
  e : R,
  m : Logical[A, R, W, S, U],
) -> Logical[A, R, W, S, U] {
  {
    iolist: s => {
      lv_map((m.iolist)({ ..s, rstate: e, }), p => {
        (p.0, { ..p.1, rstate: s.rstate, })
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
  {
    iolist: s => {
      Cons(((), { ..s, wstate: (param.wprod)(s.wstate, w), }), e => Nil(e))
    },
  }
}

///|
/// Logical.update
pub fn[R, W, S, U] logical_update(
  f : (U) -> U raise,
) -> Logical[Unit, R, W, S, U] {
  { iolist: s => Cons(((), { ..s, ustate: f(s.ustate), }), e => Nil(e)), }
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
  lv_map((m.iolist)(s), p => (p.0, p.1.sstate, p.1.wstate, p.1.ustate))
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
