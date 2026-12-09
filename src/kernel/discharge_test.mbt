///|
fn dkn(s : String) -> @kernel.KerName {
  @kernel.KerName::make(MPfile({ ids: ["Sec"], }), s)
}

///|
fn dcb(
  hyps : @kernel.NamedContext,
  body : @kernel.Constr,
  ty : @kernel.Constr,
) -> @kernel.ConstantBody {
  {
    const_hyps: hyps,
    const_univ_hyps: @kernel.empty_instance,
    const_aliasing: None,
    const_body: Def(body),
    const_type: ty,
    const_relevance: Relevant,
    const_universes: Monomorphic,
    const_inline_code: false,
    const_typing_flags: @kernel.safe_flags(@kernel.oracle_empty),
    const_def_height: None,
  }
}

///|
test "cook_constant: generalize over section variables and expand globals" {
  let env = @kernel.Env::empty()
  let ty1 = @kernel.mk_type(@kernel.type1)
  let x : @kernel.BinderAnnot = { name: Name("x"), relevance: Relevant, }
  let a : @kernel.BinderAnnot = { name: Name("A"), relevance: Relevant, }
  // Section: Variable A : Type. Variable B : Type (unused by c).
  let hyps : @kernel.NamedContext = @list.List([
    NLocalAssum("B", Relevant, ty1),
    NLocalAssum("A", Relevant, ty1),
  ])
  // c := fun x : A => x  depends on A only
  let c_hyps : @kernel.NamedContext = @list.List([
    NLocalAssum("A", Relevant, ty1),
  ])
  let c = dcb(c_hyps, Lambda(x, Var("A"), Rel(1)), Prod(x, Var("A"), Var("A")))
  let (c_info, c_inst) = @kernel.make_cooking_info(
    recursive=None,
    @kernel.EntryMap::empty(),
    c_hyps,
    @kernel.empty_ucontext,
  )
  let c2 = @kernel.cook_constant(env, c_info, c)
  assert_eq(c2.const_body, Def(Lambda(a, ty1, Lambda(x, Rel(1), Rel(1)))))
  assert_eq(c2.const_type, Prod(a, ty1, Prod(x, Rel(1), Rel(2))))
  assert_true(c2.const_hyps.is_empty())
  // d := c  in a section with A and B; d depends on A and B (say)
  let expand : @kernel.ExpandInfo = {
    consts: @sorted_map.SortedMap::empty().insert(dkn("c"), c_inst),
    minds: @sorted_map.SortedMap::empty(),
  }
  let d = dcb(
    hyps,
    Const(dkn("c"), @kernel.empty_instance),
    Prod(x, Var("A"), Var("A")),
  )
  let (d_info, _) = @kernel.make_cooking_info(
    recursive=None,
    expand,
    hyps,
    @kernel.empty_ucontext,
  )
  let env = env.add_constant(dkn("c"), c2)
  let d2 = @kernel.cook_constant(env, d_info, d)
  let b : @kernel.BinderAnnot = { name: Name("B"), relevance: Relevant, }
  // fun A B => c A
  assert_eq(
    d2.const_body,
    Def(
      Lambda(
        a,
        ty1,
        Lambda(b, ty1, App(Const(dkn("c"), @kernel.empty_instance), [Rel(2)])),
      ),
    ),
  )
  assert_eq(d2.const_type, Prod(a, ty1, Prod(b, ty1, Prod(x, Rel(2), Rel(3)))))
}

///|
test "section: push_local, push_global and close" {
  let ty1 = @kernel.mk_type(@kernel.type1)
  let sec = @kernel.open_section(custom=0, None)
  let sec = sec.push_local(NLocalAssum("A", Relevant, ty1))
  assert_eq(sec.depth(), 1)
  assert_true(sec.is_in_section(VarRef("A")))
  assert_false(sec.is_in_section(VarRef("B")))
  let inner = @kernel.open_section(custom=1, Some(sec))
  assert_eq(inner.depth(), 2)
  let (prev, entries, _, custom) = @kernel.close_section(inner)
  assert_true(prev is Some(_))
  assert_true(entries.is_empty())
  assert_eq(custom, 1)
}

///|
test "smash_rel_context" {
  let ty1 = @kernel.mk_type(@kernel.type1)
  let a : @kernel.BinderAnnot = { name: Name("A"), relevance: Relevant, }
  let l : @kernel.BinderAnnot = { name: Name("L"), relevance: Relevant, }
  let x : @kernel.BinderAnnot = { name: Name("x"), relevance: Relevant, }
  // (A : Type) (L := A) (x : L)  ~~>  (A : Type) (x : A)
  let ctx = @kernel.RelContext::of_oldest_first([
    LocalAssum(a, ty1),
    LocalDef(l, Rel(1), ty1),
    LocalAssum(x, Rel(1)),
  ])
  let s = @kernel.smash_rel_context(ctx)
  assert_eq(s.oldest_first(), [LocalAssum(a, ty1), LocalAssum(x, Rel(1))])
}
