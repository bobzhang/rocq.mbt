// Port of plugins/ltac/ftactic.ml: potentially goal-dependent tactics.
//
// Deviations:
// * The functions of the module are prefixed: [Ftactic.return] is
//   [ftactic_return], [Ftactic.bind] (and [>>=]) is [ftactic_bind],
//   [Ftactic.List.map] is [ftactic_list_map], ...; [Ftactic.t] is the alias
//   [Ftactic[A]].
// * Continuations may raise (as OCaml functions may raise exceptions); an
//   error raised by a continuation passed to [ftactic_bind] propagates as it
//   does through [Proofview.tclBIND].
// * [List.combine] on lists of different lengths ([Invalid_argument],
//   prevented by the invariant of the module) aborts.

///|
/// ['a focus]
pub(all) enum Focus[A] {
  Uniform(A)
  Depends(@list.List[A])
}

///|
/// ['a t]: type of tactics potentially goal-dependent. If it contains a
/// [Depends], then the length of the inner list is guaranteed to be the
/// number of currently focused goals. Otherwise it means the tactic does not
/// depend on the current set of focused goals.
pub type Ftactic[A] = @engine.Tactic[Focus[A]]

///|
/// [return]
pub fn[A] ftactic_return(x : A) -> Ftactic[A] {
  @engine.tcl_unit(Uniform(x))
}

///|
fn[A, B] ftac_combine(
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[(A, B)] {
  if l1.length() != l2.length() {
    abort("Invalid_argument: List.combine")
  }
  l1.zip(l2)
}

///|
/// [bind]
pub fn[A, B] ftactic_bind(
  m : Ftactic[A],
  f : (A) -> Ftactic[B] raise,
) -> Ftactic[B] {
  @engine.tcl_bind(m, r => {
    match r {
      Uniform(x) => f(x)
      Depends(l) => {
        let f2 = (arg : A) => {
          @engine.tcl_bind(f(arg), r => {
            match r {
              Uniform(x) =>
                // We dispatch the uniform result on each goal under focus, as we
                // know that the [m] argument was actually dependent.
                @engine.tcl_bind(@engine.Goal::goals(), goals => {
                  let ans = goals.map(g => (g, x))
                  @engine.tcl_unit(ans)
                })
              Depends(l) =>
                @engine.tcl_bind(@engine.Goal::goals(), goals => {
                  @engine.tcl_unit(ftac_combine(goals, l))
                })
            }
          })
        }
        // After the tactic has run, some goals which were previously produced
        // may have been solved by side effects. The values attached to such
        // goals must be discarded, otherwise the list of result would not have
        // the same length as the list of focused goals, which is an invariant
        // of the [Ftactic] module. It is the reason why a goal is attached to
        // each result above.
        let filter = (gx : (@engine.Tactic[@engine.Goal], B)) => {
          let (g, x) = gx
          @engine.tcl_bind(g, g => {
            @engine.tcl_bind(@engine.Goal::unsolved(g), b => {
              if b {
                @engine.tcl_unit(Some(x))
              } else {
                @engine.tcl_unit(None)
              }
            })
          })
        }
        let tacs = []
        for arg in l {
          tacs.push(f2(arg))
        }
        @engine.tcl_bind(@engine.tcl_dispatchl(@list.List(tacs)), l => {
          @engine.tcl_bind(ftac_pv_list_map_filter(filter, l.flatten()), filtered => {
            @engine.tcl_unit(Depends(filtered))
          })
        })
      }
    }
  })
}

///|
/// [goals]
pub fn ftactic_goals() -> Ftactic[@engine.Tactic[@engine.Goal]] {
  @engine.tcl_bind(@engine.Goal::goals(), l => @engine.tcl_unit(Depends(l)))
}

///|
/// [enter f]
pub fn[A] ftactic_enter(f : (@engine.Goal) -> Ftactic[A] raise) -> Ftactic[A] {
  ftactic_bind(ftactic_goals(), gl => {
    @engine.tcl_bind(gl, gl => @engine.wrap_exceptions(() => f(gl)))
  })
}

///|
/// [with_env t]
pub fn[A] ftactic_with_env(t : Ftactic[A]) -> Ftactic[(@kernel.Env, A)] {
  @engine.tcl_bind(t, r => {
    match r {
      Uniform(a) =>
        @engine.tcl_bind(@engine.tcl_env(), env => {
          @engine.tcl_unit(Uniform((env, a)))
        })
      Depends(l) =>
        @engine.tcl_bind(@engine.Goal::goals(), gs => {
          @engine.tcl_bind(
            @engine.tac_list_map(
              g => @engine.tcl_map((g : @engine.Goal) => g.env(), g),
              gs,
            ),
            envs => @engine.tcl_unit(Depends(ftac_combine(envs, l))),
          )
        })
    }
  })
}

///|
/// [lift t]
pub fn[A] ftactic_lift(t : @engine.Tactic[A]) -> Ftactic[A] {
  @engine.tcl_bind(t, x => @engine.tcl_unit(Uniform(x)))
}

///|
/// [run m k]: if the tactic returns unit, we can focus on the goals if
/// necessary.
pub fn[A] ftactic_run(
  m : Ftactic[A],
  k : (A) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(m, r => {
    match r {
      Uniform(v) => k(v)
      Depends(l) => {
        let tacs = []
        for x in l {
          tacs.push(k(x))
        }
        @engine.tcl_dispatch(@list.List(tacs))
      }
    }
  })
}

///|
/// [m <*> n] ([fun m n -> bind m (fun () -> n)])
pub fn[A] ftactic_seq(m : Ftactic[Unit], n : Ftactic[A]) -> Ftactic[A] {
  ftactic_bind(m, _ => n)
}

///|
/// [Self.map f x] ([x >>= fun a -> return (f a)])
pub fn[A, B] ftactic_map(f : (A) -> B raise, x : Ftactic[A]) -> Ftactic[B] {
  ftactic_bind(x, a => ftactic_return(f(a)))
}

///|
/// [List.map f l] (Monad.Make's: effects in left-to-right order).
pub fn[A, B] ftactic_list_map(
  f : (A) -> Ftactic[B] raise,
  l : @list.List[A],
) -> Ftactic[@list.List[B]] raise {
  match l {
    Empty => ftactic_return(@list.List([]))
    More(a, tail=Empty) => ftactic_map(a2 => @list.List::singleton(a2), f(a))
    More(a, tail=More(b, tail=l)) =>
      ftactic_bind(f(a), a2 => {
        ftactic_bind(f(b), b2 => {
          ftactic_map(
            (l2 : @list.List[B]) => l2.prepend(b2).prepend(a2),
            ftactic_list_map(f, l),
          )
        })
      })
  }
}

///|
/// [List.map_right f l] (Monad.Make's: effects in right-to-left order).
pub fn[A, B] ftactic_list_map_right(
  f : (A) -> Ftactic[B] raise,
  l : @list.List[A],
) -> Ftactic[@list.List[B]] raise {
  match l {
    Empty => ftactic_return(@list.List([]))
    More(a, tail=Empty) => ftactic_map(a2 => @list.List::singleton(a2), f(a))
    More(a, tail=More(b, tail=l)) =>
      ftactic_bind(ftactic_list_map_right(f, l), l2 => {
        ftactic_bind(f(b), b2 => {
          ftactic_map(a2 => l2.prepend(b2).prepend(a2), f(a))
        })
      })
  }
}

///|
/// [Proofview.Monad.List.map_filter] (Monad.Make's).
fn[A, B] ftac_pv_list_map_filter(
  f : (A) -> @engine.Tactic[B?],
  l : @list.List[A],
) -> @engine.Tactic[@list.List[B]] {
  match l {
    Empty => @engine.tcl_unit(@list.List([]))
    More(a, tail=l) =>
      @engine.tcl_bind(f(a), r => {
        match r {
          None => ftac_pv_list_map_filter(f, l)
          Some(b) =>
            @engine.tcl_bind(ftac_pv_list_map_filter(f, l), filtered => {
              @engine.tcl_unit(filtered.prepend(b))
            })
        }
      })
  }
}
