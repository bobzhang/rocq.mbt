// The EConstr / Termops / Evd traversals take error-polymorphic ([raise?])
// callbacks: an error raised by the callback propagates out of the
// traversal, as an OCaml exception does.

///|
priv suberror RcFound {
  RcFound(Int)
}

///|
test "raise callbacks: EConstr map_e propagates the error" {
  let sigma = @engine.EvarMap::empty()
  let a = @kernel.anon_relevant()
  let t : @kernel.Constr = Prod(a, @kernel.mk_set, App(Rel(1), [Rel(4)]))
  let r = try {
    ignore(
      @engine.map_e(
        sigma,
        c => if c is App(_) { raise RcFound(1) } else { c },
        t,
      ),
    )
    0
  } catch {
    RcFound(n) => n
  }
  assert_eq(r, 1)
  // Through an undefined evar: the callback sees the expanded instance.
  let (sigma, e) = sigma.new_pure_evar(
    relevance=Relevant,
    @kernel.empty_named_context_val.push(
      ProofVar,
      NLocalAssum("x", Relevant, @kernel.mk_set),
    ),
    @kernel.mk_set,
  )
  let ev : @kernel.Constr = Evar(
    e,
    @clib.SList::cons(@kernel.mk_prop, @clib.SList::empty()),
  )
  let r2 = try {
    ignore(
      @engine.map_e(
        sigma,
        c => if c is Sort(Prop) { raise RcFound(2) } else { c },
        ev,
      ),
    )
    0
  } catch {
    RcFound(n) => n
  }
  assert_eq(r2, 2)
  // Non-raising callback: sharing is kept.
  assert_true(physical_equal(@engine.map_e(sigma, c => c, t), t))
}

///|
test "raise callbacks: EConstr fold_e / iter_with_binders_e propagate" {
  let sigma = @engine.EvarMap::empty()
  let a = @kernel.anon_relevant()
  let t : @kernel.Constr = Lambda(a, @kernel.mk_set, App(Rel(1), [Rel(3)]))
  let r = try {
    @engine.fold_e(sigma, (n, c) => if c is Lambda(_) { raise RcFound(n) } else { n + 1 }, 0, t)
  } catch {
    RcFound(_) => -1
  }
  assert_eq(r, 2)
  fn free(k : Int, c : @kernel.Constr) -> Unit raise RcFound {
    match c {
      Rel(n) if n > k => raise RcFound(n - k)
      _ => {
        let g : (Int) -> Int raise RcFound = k => k + 1
        @engine.iter_with_binders_e(sigma, g, free, k, c)
      }
    }
  }

  let r2 = try {
    free(0, t)
    0
  } catch {
    RcFound(n) => n
  }
  assert_eq(r2, 2)
}

///|
test "raise callbacks: Termops and Evd traversals propagate" {
  let env = @kernel.Env::empty()
  let sigma = @engine.EvarMap::empty()
  let a = @kernel.anon_relevant()
  let t : @kernel.Constr = Lambda(a, @kernel.mk_set, App(Rel(1), [Rel(2)]))
  // The binder function sees the declaration of the binder.
  let g : (@kernel.RelDecl, Int) -> Int raise RcFound = (d, n) => if d.get_type()
    is Sort(Set) {
    raise RcFound(n)
  } else {
    n + 1
  }
  let r = try {
    ignore(
      @engine.map_constr_with_full_binders(env, sigma, g, (_, c) => c, 7, t),
    )
    0
  } catch {
    RcFound(n) => n
  }
  assert_eq(r, 7)
  let push : (@kernel.RelDecl, Int) -> Int raise RcFound = (_, n) => n + 1
  let r2 = try {
    @engine.fold_constr_with_full_binders(
      env,
      sigma,
      push,
      (_, acc, c) => if c is App(_) { raise RcFound(acc) } else { acc + 1 },
      0,
      0,
      t,
    )
  } catch {
    RcFound(n) => -n
  }
  assert_eq(r2, -1)
  // Evd folds.
  let (sigma, _) = sigma.new_pure_evar(
    relevance=Relevant,
    @kernel.empty_named_context_val,
    @kernel.mk_set,
  )
  let r3 = try {
    sigma.fold_undefined((evk, _, _) => raise RcFound(evk), 0)
  } catch {
    RcFound(_) => -1
  }
  assert_eq(r3, -1)
}
