// Visiting order of the generic traversals, as in kernel/constr.ml: the
// callbacks record the immediate subterms (all [Rel n] leaves, numbered in
// the order of the term's representation) in the order they are visited.

///|
fn tord_na() -> @kernel.BinderAnnot {
  @kernel.anon_relevant()
}

///|
fn tord_ind() -> @kernel.Inductive {
  { mind: @kernel.KerPair::make2(MPfile({ ids: ["TOrd"], }), "I"), idx: 0, }
}

///|
/// The test terms: Prod, Lambda, LetIn, Cast, App, Case (with parameters,
/// indices and two branches), Fix and CoFix with two declarations.
fn tord_terms() -> Array[(String, @kernel.Constr)] {
  let na = tord_na()
  let case_ : @kernel.Constr = Case(
    {
      ind: tord_ind(),
      npar: 2,
      cstr_ndecls: [0, 1],
      cstr_nargs: [0, 1],
      style: MatchStyle,
    },
    @kernel.empty_instance,
    [Rel(1), Rel(2)],
    { names: [na], body: Rel(3), relevance: Relevant, },
    CaseInvert([Rel(4)]),
    Rel(5),
    [{ names: [], body: Rel(6), }, { names: [na], body: Rel(7), }],
  )
  let decl : @kernel.RecDecl = {
    names: [na, na],
    types: [Rel(1), Rel(2)],
    bodies: [Rel(3), Rel(4)],
  }
  [
    ("Prod", Prod(na, Rel(1), Rel(2))),
    ("Lambda", Lambda(na, Rel(1), Rel(2))),
    ("LetIn", LetIn(na, Rel(1), Rel(2), Rel(3))),
    ("Cast", Cast(Rel(1), DEFAULTcast, Rel(2))),
    ("App", App(Rel(1), [Rel(2), Rel(3)])),
    ("Case", case_),
    ("Fix", Fix({ recindxs: [0, 0], index: 0, decl, })),
    ("CoFix", CoFix({ index: 0, decl, })),
  ]
}

///|
fn tord_rel(c : @kernel.Constr) -> Int32 {
  match c {
    Rel(n) => n
    _ => abort("tord_rel")
  }
}

///|
/// Runs [run] on every test term and prints "name: order" lines.
fn tord_show(run : (@kernel.Constr, Array[String]) -> Unit) -> String {
  let lines = []
  for nc in tord_terms() {
    let (name, c) = nc
    let seen = []
    run(c, seen)
    lines.push(name + ": " + seen.join(" "))
  }
  lines.join("\n")
}

///|
test "traversal order: map_constr is Constr.map" {
  let out = tord_show((c, seen) => {
    ignore(
      @kernel.map_constr(
        x => {
          seen.push(tord_rel(x).to_string())
          x
        },
        c,
      ),
    )
  })
  inspect(
    out,
    content=(
      #|Prod: 2 1
      #|Lambda: 2 1
      #|LetIn: 1 2 3
      #|Cast: 1 2
      #|App: 1 2 3
      #|Case: 1 2 5 4 3 6 7
      #|Fix: 1 2 3 4
      #|CoFix: 1 2 3 4
    ),
  )
}

///|
test "traversal order: map_with_binders" {
  // the binder function records when it is applied ("g")
  let out = tord_show((c, seen) => {
    let g : (Int32) -> Int32 = k => {
      seen.push("g")
      k + 1
    }
    ignore(
      @kernel.map_with_binders(
        g,
        (k, x) => {
          seen.push("\{tord_rel(x)}@\{k}")
          x
        },
        0,
        c,
      ),
    )
  })
  inspect(
    out,
    content=(
      #|Prod: 1@0 g 2@1
      #|Lambda: 1@0 g 2@1
      #|LetIn: 1@0 2@0 g 3@1
      #|Cast: 1@0 2@0
      #|App: 1@0 2@0 3@0
      #|Case: 1@0 2@0 g 3@1 4@0 5@0 6@0 g 7@1
      #|Fix: 1@0 2@0 g g 3@2 4@2
      #|CoFix: 1@0 2@0 g g 3@2 4@2
    ),
  )
}

///|
test "traversal order: fold_constr is Constr.fold" {
  let out = tord_show((c, seen) => {
    ignore(
      @kernel.fold_constr(
        (acc, x) => {
          seen.push(tord_rel(x).to_string())
          acc
        },
        (),
        c,
      ),
    )
  })
  // Fix/CoFix: each type followed by its body
  inspect(
    out,
    content=(
      #|Prod: 1 2
      #|Lambda: 1 2
      #|LetIn: 1 2 3
      #|Cast: 1 2
      #|App: 1 2 3
      #|Case: 1 2 3 4 5 6 7
      #|Fix: 1 3 2 4
      #|CoFix: 1 3 2 4
    ),
  )
}

///|
test "traversal order: fold_with_binders is Constr.fold_constr_with_binders" {
  let out = tord_show((c, seen) => {
    let g : (Int32) -> Int32 = k => {
      seen.push("g")
      k + 1
    }
    ignore(
      @kernel.fold_with_binders(
        g,
        (k, acc, x) => {
          seen.push("\{tord_rel(x)}@\{k}")
          acc
        },
        0,
        (),
        c,
      ),
    )
  })
  // [g] is applied after the type is folded (OCaml's right-to-left
  // evaluation of [f (g n) (f n acc t) c]); a fixpoint computes the lifted
  // index first, then folds each type followed by its body
  inspect(
    out,
    content=(
      #|Prod: 1@0 g 2@1
      #|Lambda: 1@0 g 2@1
      #|LetIn: 1@0 2@0 g 3@1
      #|Cast: 1@0 2@0
      #|App: 1@0 2@0 3@0
      #|Case: 1@0 2@0 g 3@1 4@0 5@0 6@0 g 7@1
      #|Fix: g g 1@0 3@2 2@0 4@2
      #|CoFix: g g 1@0 3@2 2@0 4@2
    ),
  )
}

///|
test "traversal order: iter_constr and iter_with_binders" {
  let out = tord_show((c, seen) => {
    @kernel.iter_constr(x => seen.push(tord_rel(x).to_string()), c)
  })
  inspect(
    out,
    content=(
      #|Prod: 1 2
      #|Lambda: 1 2
      #|LetIn: 1 2 3
      #|Cast: 1 2
      #|App: 1 2 3
      #|Case: 1 2 3 4 5 6 7
      #|Fix: 1 2 3 4
      #|CoFix: 1 2 3 4
    ),
  )
  let out = tord_show((c, seen) => {
    let g : (Int32) -> Int32 = k => {
      seen.push("g")
      k + 1
    }
    @kernel.iter_with_binders(
      g,
      (k, x) => seen.push("\{tord_rel(x)}@\{k}"),
      0,
      c,
    )
  })
  inspect(
    out,
    content=(
      #|Prod: 1@0 g 2@1
      #|Lambda: 1@0 g 2@1
      #|LetIn: 1@0 2@0 g 3@1
      #|Cast: 1@0 2@0
      #|App: 1@0 2@0 3@0
      #|Case: 1@0 2@0 g 3@1 4@0 5@0 6@0 g 7@1
      #|Fix: 1@0 2@0 g g 3@2 4@2
      #|CoFix: 1@0 2@0 g g 3@2 4@2
    ),
  )
}

///|
test "traversal order: map_constr keeps sharing, map_with_binders rebuilds cofixpoints" {
  for nc in tord_terms() {
    let (name, c) = nc
    let id1 = @kernel.map_constr(x => x, c)
    assert_true(physical_equal(id1, c), msg=name)
    let id2 = @kernel.map_with_binders(k => k + 1, (_, x) => x, 0, c)
    // upstream's [map_with_binders] always rebuilds a [CoFix]
    assert_eq(physical_equal(id2, c), name != "CoFix", msg=name)
    assert_eq(id2, c)
  }
}
