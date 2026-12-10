// Noncritical OCaml exceptions ([Not_found], [Failure], [Invalid_argument],
// [AlreadyDeclared]) raised by the kernel are catchable errors (not
// [abort]): a handler can observe them, as [try ... with] can in OCaml.
// The helpers [ind_t_*] are defined in inductive_test.mbt.

///|
test "Environ.lookup_rel raises NotFound on an unbound index" {
  let env = @kernel.Env::empty()
  let r = try {
    ignore(env.lookup_rel(1))
    "found"
  } catch {
    @clib.NotFound => "Not_found"
  }
  assert_eq(r, "Not_found")
  // a bound index is found
  let env = env.push_rel(LocalAssum(ind_t_na("x"), @kernel.mk_set))
  assert_eq(env.lookup_rel(1).name(), Name("x"))
}

///|
test "Relevanceops raise NotFound on unbound variables" {
  let env = @kernel.Env::empty()
  let r1 = try {
    ignore(@kernel.relevance_of_var(env, "x"))
    "found"
  } catch {
    @clib.NotFound => "Not_found"
  }
  assert_eq(r1, "Not_found")
  let r2 = try {
    ignore(@kernel.relevance_of_term(env, Rel(3)))
    "found"
  } catch {
    @clib.NotFound => "Not_found"
  }
  assert_eq(r2, "Not_found")
}

///|
test "Typeops.type_of_global_in_context raises NotFound on an unbound VarRef" {
  let env = @kernel.Env::empty()
  let r = try {
    ignore(@kernel.type_of_global_in_context(env, VarRef("x")))
    "found"
  } catch {
    @clib.NotFound => "Not_found"
  }
  assert_eq(r, "Not_found")
}

///|
test "QGraph.add_quality raises AlreadyDeclared" {
  let q : @kernel.Quality = QVar(QV(7))
  let g = @kernel.QGraph::initial().add_quality(q)
  let r = try {
    ignore(g.add_quality(q))
    "added"
  } catch {
    @kernel.AlreadyDeclared => "AlreadyDeclared"
    _ => "other"
  }
  assert_eq(r, "AlreadyDeclared")
}

///|
test "guard checking: split_struct_arg raises Invalid_argument" {
  // Definition h := fix g (m : nat) {struct m} : nat := g.
  // fix f (n : nat) {struct n} : nat := f (h n)
  // The inner fixpoint has no abstraction for its structural argument; it is
  // only reached by unfolding [h] when computing the subterm information of
  // the argument of the recursive call, where OCaml's [split_struct_arg]
  // raises [Invalid_argument].
  let nat_to_nat = @kernel.Constr::Prod(ind_t_na("m"), ind_t_nat, ind_t_nat)
  let g = @kernel.Constr::Fix(ind_t_fix("g", nat_to_nat, 0, Rel(1)))
  let h = ind_t_kn("h")
  let env = ind_t_env().add_constant(h, mk_cb(Def(g), nat_to_nat))
  let fix = ind_t_fix(
    "f",
    Prod(ind_t_na("n"), ind_t_nat, ind_t_nat),
    0,
    Lambda(
      ind_t_na("n"),
      ind_t_nat,
      App(Rel(2), [App(Const(h, @kernel.empty_instance), [Rel(1)])]),
    ),
  )
  let r = try {
    @kernel.check_fix(env, fix)
    "ok"
  } catch {
    @clib.InvalidArgument(msg) => "Invalid_argument \{msg}"
    @kernel.TypeError(_, _) =>
      ind_t_guard_error(() => @kernel.check_fix(env, fix))
    e => "\{e}"
  }
  assert_eq(r, "Invalid_argument split_struct_arg")
}
