// Tests for canonical.mbt: [Canonical.declare_canonical_structure].
// The library [CanonTest] declares:
//   Inductive nat : Set := O : nat | S : nat -> nat.
//   Inductive R : Set := mkR (x : nat) (y : nat).       (a structure)
//   Parameter px : R -> nat.  Parameter py : R -> nat.  (its projections)
//   Definition d0 : nat := O.  Definition d1 : nat := O.
//   Definition inst : R := mkR (S O) O.
//   Section Sec.
//     Variable v : nat.
//     Definition sinst : R := mkR O (S v).
//     Let linst : R := mkR d0 d0.
//     Definition ginst : R := mkR d1 d1.
//   End Sec.

///|
fn canon_t_kn(dp : @kernel.DirPath, l : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile(dp), l)
}

///|
/// The solutions of the canonical instances of projection [p], with the
/// head of the value they are indexed by.
fn canon_t_entries(p : @kernel.Constant) -> Array[String] {
  let env = @library.Global::env()
  @pretyping.CSTable::entries_for(env, projection=ConstRef(p))
  .to_array()
  .map(e => {
    let v = match e.value {
      Const_cs(gr) => gr.to_string()
      _ => "other"
    }
    v + " => " + e.solution.to_string()
  })
}

///|
fn canon_t_setup() -> @kernel.DirPath raise {
  let dp = asm_t_fresh("CanonTest")
  let (nat_kn, _) = @library.Global::add_mind(
    "nat",
    asm_t_ind_entry("nat", @kernel.mk_set, ["O", "S"], [
      Rel(1),
      Prod(asm_t_na("n"), Rel(1), Rel(2)),
    ]),
  )
  let nat_ind : @kernel.Inductive = { mind: nat_kn, idx: 0, }
  let nat = @kernel.mk_ind(nat_ind)
  asm_t_push(dp, "nat", IndRef(nat_ind))
  let (r_kn, _) = @library.Global::add_mind(
    "R",
    asm_t_ind_entry("R", @kernel.mk_set, ["mkR"], [
      Prod(asm_t_na("x"), nat, Prod(asm_t_na("y"), nat, Rel(3))),
    ]),
  )
  let r_ind : @kernel.Inductive = { mind: r_kn, idx: 0, }
  asm_t_push(dp, "R", IndRef(r_ind))
  let r = @kernel.mk_ind(r_ind)
  let px = @library.Global::add_constant(
    "px",
    asm_t_param(Prod(asm_t_na("r"), r, nat)),
  )
  let py = @library.Global::add_constant(
    "py",
    asm_t_param(Prod(asm_t_na("r"), r, nat)),
  )
  asm_t_push(dp, "px", ConstRef(px))
  asm_t_push(dp, "py", ConstRef(py))
  let proj = (name : String, kn : @kernel.Constant) => @pretyping.StructureProjection::{
    proj_name: Name(name),
    proj_true: true,
    proj_canonical: true,
    proj_body: Some(kn),
  }
  let env = @library.Global::env()
  @pretyping.Structure::register(
    @pretyping.Structure::make(
      env,
      r_ind,
      @list.List([proj("x", px), proj("y", py)]),
    ),
  )
  let o = @kernel.mk_construct({ ind: nat_ind, idx: 1, })
  let s = @kernel.mk_construct({ ind: nat_ind, idx: 2, })
  let mk_r = @kernel.mk_construct({ ind: r_ind, idx: 1, })
  ignore(@library.Global::add_constant("d0", asm_t_def(o)))
  ignore(@library.Global::add_constant("d1", asm_t_def(o)))
  let inst = @library.Global::add_constant(
    "inst",
    asm_t_def(@kernel.mk_app(mk_r, [@kernel.mk_app(s, [o]), o])),
  )
  asm_t_push(dp, "inst", ConstRef(inst))
  dp
}

///|
test "canonical: declare a canonical instance" {
  let dp = canon_t_setup()
  let px = canon_t_kn(dp, "px")
  let py = canon_t_kn(dp, "py")
  let env = @library.Global::env()
  assert_false(@pretyping.CSTable::is_canonical_projection(env, px))
  // Canonical inst.
  @vernac.declare_canonical_structure(ConstRef(canon_t_kn(dp, "inst")))
  assert_true(@pretyping.CSTable::is_canonical_projection(env, px))
  assert_eq(canon_t_entries(px), ["CanonTest.nat,0,2 => CanonTest.inst"])
  assert_eq(canon_t_entries(py), ["CanonTest.nat,0,1 => CanonTest.inst"])
  // Not an instance of a structure.
  let msg = try {
    @vernac.declare_canonical_structure(
      IndRef({ mind: canon_t_kn(dp, "R"), idx: 0, }),
    )
    "no error"
  } catch {
    @lib.UserError(_, pp) => @lib.string_of_ppcmds(pp)
    _ => "other error"
  }
  assert_eq(
    msg, "Could not declare a canonical structure R.\nExpected an instance of a record or structure.",
  )
  let msg = try {
    @vernac.declare_canonical_structure(ConstRef(canon_t_kn(dp, "px")))
    "no error"
  } catch {
    @lib.UserError(_, pp) => @lib.string_of_ppcmds(pp)
    _ => "other error"
  }
  assert_eq(
    msg, "Could not declare a canonical structure px.\nCould not find its value in the global environment.",
  )
}

///|
test "canonical: instances declared in a section" {
  let dp = canon_t_setup()
  let px = canon_t_kn(dp, "px")
  let py = canon_t_kn(dp, "py")
  let nat_ind : @kernel.Inductive = { mind: canon_t_kn(dp, "nat"), idx: 0, }
  let nat = @kernel.mk_ind(nat_ind)
  let o = @kernel.mk_construct({ ind: nat_ind, idx: 1, })
  let s = @kernel.mk_construct({ ind: nat_ind, idx: 2, })
  let mk_r = @kernel.mk_construct({
    ind: { mind: canon_t_kn(dp, "R"), idx: 0, },
    idx: 1,
  })
  let d0 = @kernel.mk_const(canon_t_kn(dp, "d0"))
  let d1 = @kernel.mk_const(canon_t_kn(dp, "d1"))
  @vernac.declare_canonical_structure(ConstRef(canon_t_kn(dp, "inst")))
  @library.LibInterp::open_section("Sec")
  @library.Global::push_named_assum(("v", nat))
  let sinst = @library.Global::add_constant(
    "sinst",
    asm_t_def(@kernel.mk_app(mk_r, [o, @kernel.mk_app(s, [Var("v")])])),
  )
  asm_t_push(dp, "sinst", ConstRef(sinst))
  @library.Global::push_named_def(
    (
      "linst",
      { secdef_body: @kernel.mk_app(mk_r, [d0, d0]), secdef_type: None, },
    ),
  )
  let ginst = @library.Global::add_constant(
    "ginst",
    asm_t_def(@kernel.mk_app(mk_r, [d1, d1])),
  )
  asm_t_push(dp, "ginst", ConstRef(ginst))
  // Canonical sinst.  Canonical linst.  #[local] Canonical ginst.
  @vernac.declare_canonical_structure(ConstRef(sinst))
  @vernac.declare_canonical_structure(VarRef("linst"))
  @vernac.declare_canonical_structure(local_=true, ConstRef(ginst))
  assert_eq(canon_t_entries(px), [
    "CanonTest.d0 => linst", "CanonTest.d1 => CanonTest.ginst", "CanonTest.nat,0,1 => CanonTest.sinst",
    "CanonTest.nat,0,2 => CanonTest.inst",
  ])
  assert_eq(canon_t_entries(py), [
    "CanonTest.d0 => linst", "CanonTest.d1 => CanonTest.ginst", "CanonTest.nat,0,1 => CanonTest.inst",
    "CanonTest.nat,0,2 => CanonTest.sinst",
  ])
  // End Sec: the section-local and #[local] instances are not discharged.
  let discharged = @library.LibInterp::close_section()
  for d in discharged {
    match d {
      DischargedLeaf(o) => @library.Lib::add_discharged_leaf(o)
      DischargedExport(_) => ()
    }
  }
  assert_eq(canon_t_entries(px), [
    "CanonTest.nat,0,1 => CanonTest.sinst", "CanonTest.nat,0,2 => CanonTest.inst",
  ])
  assert_eq(canon_t_entries(py), [
    "CanonTest.nat,0,1 => CanonTest.inst", "CanonTest.nat,0,2 => CanonTest.sinst",
  ])
  // sinst is now abstracted over v, and still canonical.
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  guard @pretyping.CanonicalSolution::find(
      env,
      sigma,
      (ConstRef(py), Const_cs(ConstructRef({ ind: nat_ind, idx: 2, }))),
    )
    is Some((_, sol)) else {
    fail("no canonical solution for py")
  }
  assert_eq(sol.constant, @kernel.mk_const(sinst))
  assert_eq(sol.abstractions_ty.length(), 1)
}
