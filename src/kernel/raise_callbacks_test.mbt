// The traversals of the kernel take error-polymorphic ([raise?]) callbacks:
// an error raised by the callback aborts the traversal and propagates, as an
// OCaml exception does; non-raising callbacks give non-raising calls.

///|
priv suberror RcStop {
  RcStop(Int)
}

///|
fn rc_term() -> @kernel.Constr {
  let a = @kernel.anon_relevant()
  // fun (x : Set) => x (Rel 7) Prop
  Lambda(a, @kernel.mk_set, App(Rel(1), [Rel(7), @kernel.mk_prop]))
}

///|
test "raise callbacks: fold_constr propagates the error" {
  let app = @kernel.Constr::App(Rel(1), [Rel(7), @kernel.mk_prop])
  let visited = []
  let r = try {
    @kernel.fold_constr(
      (n, c) => {
        visited.push(c)
        match c {
          Rel(7) => raise RcStop(n)
          _ => n + 1
        }
      },
      0,
      app,
    )
  } catch {
    RcStop(n) => -n - 1
  }
  // Rel 1 is visited (n = 1), then Rel 7 raises: Prop is never visited.
  assert_eq(r, -2)
  assert_eq(visited.length(), 2)
  // A non-raising callback gives a non-raising call.
  assert_eq(@kernel.fold_constr((n, _) => n + 1, 0, app), 3)
}

///|
test "raise callbacks: map_constr and map_with_binders propagate the error" {
  let t = rc_term()
  fn f(k : Int, c : @kernel.Constr) -> @kernel.Constr raise RcStop {
    match c {
      Rel(n) if n > k + 1 => raise RcStop(n)
      _ => {
        // [g] comes before [f]: an arrow lambda would be inferred as
        // non-raising and fix the error type of the call to "no error".
        let g : (Int) -> Int raise RcStop = k => k + 1
        @kernel.map_with_binders(g, f, k, c)
      }
    }
  }

  let r = try {
    ignore(f(0, t))
    None
  } catch {
    RcStop(n) => Some(n)
  }
  assert_eq(r, Some(7))
  let r2 = try {
    ignore(
      @kernel.map_constr(
        c => if c is App(_) { raise RcStop(0) } else { c },
        Lambda(@kernel.anon_relevant(), @kernel.mk_set, App(Rel(1), [Rel(1)])),
      ),
    )
    false
  } catch {
    RcStop(_) => true
  }
  assert_true(r2)
  // Non-raising: sharing is kept.
  assert_true(physical_equal(@kernel.map_constr(c => c, t), t))
}

///|
test "raise callbacks: iter_constr and Env folds propagate the error" {
  let r = try {
    @kernel.iter_constr(
      c => if c is Sort(_) { raise RcStop(1) },
      rc_term(),
    )
    0
  } catch {
    RcStop(n) => n
  }
  assert_eq(r, 1)
  let a = @kernel.anon_relevant()
  let env = @kernel.Env::empty()
    .push_rel(LocalAssum(a, @kernel.mk_set))
    .push_rel(LocalAssum(a, @kernel.mk_prop))
    .push_rel(LocalAssum(a, Rel(1)))
  let seen = []
  let r2 = try {
    env.fold_rel_context(
      (_, d, n) => {
        seen.push(n)
        if d.get_type() is Sort(Prop) {
          raise RcStop(n)
        }
        n + 1
      },
      init=0,
    )
  } catch {
    RcStop(n) => -n
  }
  // The oldest declaration (Set) is folded first, then Prop raises.
  assert_eq(r2, -1)
  assert_eq(seen, [0, 1])
  assert_eq(env.fold_rel_context((_, _, n) => n + 1, init=0), 3)
  // Context declarations.
  let d : @kernel.RelDecl = LocalDef(a, Rel(3), @kernel.mk_set)
  let r3 = try {
    ignore(d.map(c => if c is Rel(_) { raise RcStop(3) } else { c }))
    0
  } catch {
    RcStop(n) => n
  }
  assert_eq(r3, 3)
}
