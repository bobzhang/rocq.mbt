// Tests for rec_lemmas.mbt: [RecLemmas.find_mutually_recursive_statements].
// The library [RecLemmasTest] declares:
//   Inductive nat : Set := O : nat | S : nat -> nat.
//   Inductive bool : Set := true : bool | false : bool.
//   CoInductive stream : Set := scons : nat -> stream -> stream.
//   Definition mynat : Set := nat.

///|
fn reclem_t_setup() -> (
  @kernel.Constr,
  @kernel.Constr,
  @kernel.Constr,
  @kernel.Constr,
  @kernel.Inductive,
) raise {
  let dp = asm_t_fresh("RecLemmasTest")
  let (nat_kn, _) = @library.Global::add_mind(
    "nat",
    asm_t_ind_entry("nat", @kernel.mk_set, ["O", "S"], [
      Rel(1),
      Prod(asm_t_na("n"), Rel(1), Rel(2)),
    ]),
  )
  let nat = @kernel.mk_ind({ mind: nat_kn, idx: 0, })
  let (bool_kn, _) = @library.Global::add_mind(
    "bool",
    asm_t_ind_entry("bool", @kernel.mk_set, ["true", "false"], [Rel(1), Rel(1)]),
  )
  let bool = @kernel.mk_ind({ mind: bool_kn, idx: 0, })
  let (stream_kn, _) = @library.Global::add_mind(
    "stream",
    asm_t_ind_entry(
      "stream",
      @kernel.mk_set,
      ["scons"],
      [Prod(asm_t_na("h"), nat, Prod(asm_t_na("t"), Rel(2), Rel(3)))],
      finite=CoFinite,
    ),
  )
  let stream = @kernel.mk_ind({ mind: stream_kn, idx: 0, })
  let mynat = @library.Global::add_constant("mynat", asm_t_def(nat))
  ignore(dp)
  (nat, bool, stream, @kernel.mk_const(mynat), { mind: stream_kn, idx: 0, })
}

///|
fn reclem_t_guard(g : @pretyping.PossibleGuard) -> String {
  let fix = g.possible_fix_indices
    .to_array()
    .map(l => "[" + l.to_array().map(i => i.to_string()).join(",") + "]")
    .join(",")
  "cofix=" + g.possibly_cofix.to_string() + " fix=[" + fix + "]"
}

///|
fn reclem_t_arrows(
  doms : Array[@kernel.Constr],
  ccl : @kernel.Constr,
) -> @kernel.Constr {
  let mut c = ccl
  for i = doms.length() - 1; i >= 0; i = i - 1 {
    c = Prod(asm_t_na("x" + i.to_string()), doms[i], @kernel.lift(1, c))
  }
  c
}

///|
test "rec_lemmas: fixpoint indices and coinductive conclusions" {
  let (nat, bool, stream, mynat, _) = reclem_t_setup()
  let sigma = @engine.EvarMap::from_env(@library.Global::env())
  let empty = @kernel.empty_rel_context
  let find = (ctxs : Array[@kernel.RelContext], ccls : Array[@kernel.Constr]) => {
    reclem_t_guard(
      @vernac.find_mutually_recursive_statements(
        sigma,
        @list.List(ctxs),
        @list.List(ccls),
      ),
    )
  }
  // Lemma a : forall (n m : nat), nat
  // with b : forall (b : bool) (n : nat), nat.
  assert_eq(
    find([empty, empty], [
      reclem_t_arrows([nat, nat], nat),
      reclem_t_arrows([bool, nat], nat),
    ]),
    "cofix=false fix=[[0,1],[0,1]]",
  )
  // A single statement; premises are reduced to head normal form
  // (mynat is nat), non-inductive premises are skipped but counted.
  assert_eq(
    find([empty], [reclem_t_arrows([@kernel.mk_set, mynat, bool], nat)]),
    "cofix=false fix=[[1,2]]",
  )
  // Binders of the context come first (outermost), then the products.
  let ctx = empty.push(LocalAssum(asm_t_na("n"), nat))
  assert_eq(
    find([ctx], [reclem_t_arrows([bool], nat)]),
    "cofix=false fix=[[0,1]]",
  )
  // Let-ins are not premises.
  let ctx2 = empty
    .push(LocalAssum(asm_t_na("n"), nat))
    .push(LocalDef(asm_t_na("k"), Rel(1), nat))
  assert_eq(find([ctx2], [bool]), "cofix=false fix=[[0]]")
  // A coinductive conclusion.
  assert_eq(
    find([empty, empty], [
      reclem_t_arrows([nat], stream),
      reclem_t_arrows([bool], stream),
    ]),
    "cofix=true fix=[]",
  )
  // Coinductive premises are not recursive arguments.
  assert_eq(
    find([empty], [reclem_t_arrows([stream, nat], stream)]),
    "cofix=true fix=[[1]]",
  )
}

///|
test "rec_lemmas: no common inductive premise" {
  let (nat, bool, stream, _, _) = reclem_t_setup()
  let sigma = @engine.EvarMap::from_env(@library.Global::env())
  let empty = @kernel.empty_rel_context
  let msg = try {
    ignore(
      @vernac.find_mutually_recursive_statements(
        sigma,
        @list.List([empty, empty]),
        @list.List([
          reclem_t_arrows([bool], nat),
          reclem_t_arrows([nat], stream),
        ]),
      ),
    )
    "no error"
  } catch {
    @lib.UserError(_, pp) => @lib.string_of_ppcmds(pp)
    _ => "other error"
  }
  assert_eq(
    msg, "Cannot find common (mutual) inductive premises or coinductive conclusions in the statements.",
  )
}
