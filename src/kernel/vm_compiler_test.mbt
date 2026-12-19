// Tests of the bytecode compiler (vmbytegen.mbt, vmemitcodes.mbt): small
// closed terms are compiled, the words are decoded back into instructions
// and the label operands are checked to land on instruction boundaries.

///|
fn vmc_kn(s : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile({ ids: ["VmcTest"], }), s)
}

///|
fn vmc_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn vmc_cb(
  body : @kernel.ConstantDef,
  ty : @kernel.Constr,
) -> @kernel.ConstantBody {
  {
    const_hyps: @list.List([]),
    const_univ_hyps: @kernel.empty_instance,
    const_aliasing: None,
    const_body: body,
    const_type: ty,
    const_relevance: Relevant,
    const_universes: Monomorphic,
    const_inline_code: false,
    const_typing_flags: @kernel.safe_flags(@kernel.oracle_empty),
    const_def_height: None,
  }
}

///|
let vmc_nat_ind : @kernel.Inductive = { mind: vmc_kn("nat"), idx: 0, }

///|
let vmc_bool_ind : @kernel.Inductive = { mind: vmc_kn("bool"), idx: 0, }

///|
let vmc_nat : @kernel.Constr = @kernel.mk_ind(vmc_nat_ind)

///|
let vmc_bool : @kernel.Constr = @kernel.mk_ind(vmc_bool_ind)

///|
fn vmc_oib(
  name : String,
  ind : @kernel.Inductive,
  consnames : Array[String],
  user_lc : Array[@kernel.Constr],
  nf_lc : Array[(@kernel.RelContext, @kernel.Constr)],
  consnrealargs : Array[Int32],
  recargs_of : (@kernel.WfPaths) -> Array[Array[@kernel.WfPaths]],
) -> @kernel.OneInductiveBody {
  let rc : Array[@kernel.WfPaths] = @kernel.Rtree::mk_rec_calls(1)
  let paths = @kernel.mk_paths(Mrec(RecArgInd(ind)), recargs_of(rc[0]))
  let recargs = @kernel.Rtree::mk_rec([paths])[0] catch { _ => abort("mk_rec") }
  let automaton = @kernel.Automaton::make(recargs).compact(
    @kernel.compare_recarg,
  )
  {
    mind_typename: name,
    mind_arity_ctxt: @kernel.empty_rel_context,
    mind_sort: Set,
    mind_user_arity: @kernel.mk_set,
    mind_record: NotRecord,
    mind_consnames: consnames,
    mind_user_lc: user_lc,
    mind_nrealargs: 0,
    mind_nrealdecls: 0,
    mind_squashed: None,
    mind_nf_lc: nf_lc,
    mind_consnrealargs: consnrealargs,
    mind_consnrealdecls: consnrealargs,
    mind_recargs: recargs,
    mind_automaton: automaton,
    mind_relevance: Relevant,
    mind_relies_on_indices_not_mattering: false,
    mind_nb_constant: consnrealargs.iter().filter(n => n == 0).count(),
    mind_nb_args: consnrealargs.iter().filter(n => n != 0).count(),
  }
}

///|
fn vmc_mib(oib : @kernel.OneInductiveBody) -> @kernel.MutualInductiveBody {
  {
    mind_aliasing: None,
    mind_packets: [oib],
    mind_finite: Finite,
    mind_hyps: @list.List([]),
    mind_univ_hyps: @kernel.empty_instance,
    mind_nparams: 0,
    mind_nparams_rec: 0,
    mind_params_ctxt: @kernel.empty_rel_context,
    mind_universes: Monomorphic,
    mind_template: None,
    mind_variance: None,
    mind_sec_variance: None,
    mind_private: None,
    mind_typing_flags: @kernel.safe_flags(@kernel.oracle_empty),
  }
}

///|
/// An environment with [nat] (O, S), [bool] (true, false) and the
/// primitive integers [int] with [add].
fn vmc_env() -> @kernel.Env raise {
  let nat_ctx = @kernel.empty_rel_context.push(LocalAssum(vmc_na("n"), vmc_nat))
  let nat_oib = vmc_oib(
    "nat",
    vmc_nat_ind,
    ["O", "S"],
    [vmc_nat, Prod(vmc_na("n"), vmc_nat, vmc_nat)],
    [(@kernel.empty_rel_context, vmc_nat), (nat_ctx, vmc_nat)],
    [0, 1],
    self_ => [[], [self_]],
  )
  let bool_oib = vmc_oib(
    "bool",
    vmc_bool_ind,
    ["true", "false"],
    [vmc_bool, vmc_bool],
    [
      (@kernel.empty_rel_context, vmc_bool),
      (@kernel.empty_rel_context, vmc_bool),
    ],
    [0, 0],
    _ => [[], []],
  )
  let env = @kernel.Env::empty()
    .add_mind(vmc_kn("nat"), vmc_mib(nat_oib))
    .add_mind(vmc_kn("bool"), vmc_mib(bool_oib))
  let int_kn = vmc_kn("int")
  let int_t = @kernel.Constr::Const(int_kn, @kernel.empty_instance)
  let env = env.add_constant(int_kn, vmc_cb(Undef(None), @kernel.mk_set))
  let env = @kernel.add_retroknowledge(env, Register_type(PT_int63, int_kn))
  let add_ty = @kernel.mk_arrow(
    int_t,
    Relevant,
    @kernel.mk_arrow(int_t, Relevant, int_t),
  )
  env.add_constant(vmc_kn("add"), vmc_cb(Primitive(Int63add), add_ty))
}

///|
/// Compile a closed term.
fn vmc_compile(
  env : @kernel.Env,
  c : @kernel.Constr,
) -> (Array[Bool], @kernel.ToPatch, @kernel.Patches) raise {
  match
    @kernel.vm_compile(
      share=true,
      fail_on_error=true,
      env,
      @kernel.empty_evars(env),
      c,
    ) {
    Some(r) => r
    None => fail("VM disabled")
  }
}

///|
/// Decode the words of a code into the names of its instructions, checking
/// that every label operand lands on the start of an instruction and that
/// every relocation is an operand.
fn vmc_decode(tp : @kernel.ToPatch) -> Array[String] raise {
  let code = tp.tp_code
  let starts : Array[Int32] = []
  let names : Array[String] = []
  // (target, what)
  let targets : Array[(Int32, String)] = []
  let mut pc = 0
  while pc < code.length() {
    let op = code[pc]
    starts.push(pc)
    names.push(@kernel.vm_opcode_names[op])
    let arity = @kernel.vm_opcode_arity[op]
    let size = if op == @kernel.OP_SWITCH {
      let w = code[pc + 1]
      let lenb = w & 0xff
      let lenc = w >> 8
      let org = pc + 2
      for i in 0..<(lenb + lenc) {
        targets.push((org + code[org + i], "switch"))
      }
      2 + lenb + lenc
    } else if op == @kernel.OP_CLOSUREREC || op == @kernel.OP_CLOSURECOFIX {
      let n = code[pc + 1]
      let org_t = pc + 4
      let org_b = pc + 4 + n
      for i in 0..<n {
        targets.push((org_t + code[org_t + i], "fix type"))
        targets.push((org_b + code[org_b + i], "fix body"))
      }
      4 + 2 * n
    } else {
      if op == @kernel.OP_CLOSURE {
        targets.push((pc + 2 + code[pc + 2], "closure"))
      } else if op == @kernel.OP_PUSH_RETADDR || op == @kernel.OP_BRANCH {
        targets.push((pc + 1 + code[pc + 1], "retaddr/branch"))
      } else if op == @kernel.OP_MAKESWITCHBLOCK {
        targets.push((pc + 1 + code[pc + 1], "switch type"))
        targets.push((pc + 2 + code[pc + 2], "switch code"))
      } else if op >= @kernel.OP_CHECKCAMLCALL2_1 &&
        op <= @kernel.OP_CHECKCAMLCALL3_1 {
        targets.push((pc + 1 + code[pc + 1], "camlcall"))
      }
      1 + arity
    }
    pc += size
  }
  assert_eq(pc, code.length())
  for t in targets {
    if !starts.contains(t.0) {
      fail("label (\{t.1}) to \{t.0} is not an instruction start")
    }
  }
  for p in tp.tp_pos {
    if starts.contains(p) {
      fail("relocation at instruction start \{p}")
    }
  }
  names
}

///|
test "vm compile: identity" {
  let env = vmc_env()
  let id = @kernel.Constr::Lambda(vmc_na("x"), @kernel.mk_set, Rel(1))
  let (mask, tp, pl) = vmc_compile(env, id)
  assert_eq(mask, [])
  // CLOSURE 0 L; STOP; L: ACC0; RETURN 1
  assert_eq(Array::from_iter(tp.tp_code.iter()), [
    @kernel.OP_CLOSURE,
    0,
    2,
    @kernel.OP_STOP,
    @kernel.OP_ACC0,
    @kernel.OP_RETURN,
    1,
  ])
  assert_eq(vmc_decode(tp), ["CLOSURE", "STOP", "ACC0", "RETURN"])
  assert_eq(pl.reloc_infos.length(), 0)
  assert_eq(tp.tp_fv.length(), 0)
  // the patched code is copied into the arena
  let (ptr, fv) = @kernel.patch((tp, pl), _ => 0)
  assert_eq(fv.length(), 0)
  let arena = @kernel.vm_code()
  for i, w in tp.tp_code {
    assert_eq(arena[ptr + i], w)
  }
}

///|
test "vm compile: unused argument mask" {
  let env = vmc_env()
  // fun x y => y (the mask drops the trailing used arguments)
  let k = @kernel.Constr::Lambda(
    vmc_na("x"),
    @kernel.mk_set,
    Lambda(vmc_na("y"), @kernel.mk_set, Rel(1)),
  )
  let (mask, tp, _) = vmc_compile(env, k)
  assert_eq(mask, [false])
  // the stack is x : y : ..., so y (Rel 1) is sp[1]
  assert_eq(vmc_decode(tp), [
    "CLOSURE", "STOP", "RESTART", "GRAB", "ACC1", "RETURN",
  ])
  // fun x y => x: the trailing unused argument stays in the mask
  let k = @kernel.Constr::Lambda(
    vmc_na("x"),
    @kernel.mk_set,
    Lambda(vmc_na("y"), @kernel.mk_set, Rel(2)),
  )
  let (mask, _, _) = vmc_compile(env, k)
  assert_eq(mask, [true, false])
}

///|
test "vm compile: match on bool" {
  let env = vmc_env()
  let tt = @kernel.mk_construct({ ind: vmc_bool_ind, idx: 1, })
  let ff = @kernel.mk_construct({ ind: vmc_bool_ind, idx: 2, })
  let case_ = @kernel.Constr::Case(
    {
      ind: vmc_bool_ind,
      npar: 0,
      cstr_ndecls: [0, 0],
      cstr_nargs: [0, 0],
      style: IfStyle,
    },
    @kernel.empty_instance,
    [],
    { names: [@kernel.anon_relevant()], body: vmc_bool, relevance: Relevant, },
    NoInvert,
    Rel(1),
    [{ names: [], body: ff, }, { names: [], body: tt, }],
  )
  let neg = @kernel.Constr::Lambda(vmc_na("b"), vmc_bool, case_)
  let (mask, tp, pl) = vmc_compile(env, neg)
  assert_eq(mask, [])
  let names = vmc_decode(tp)
  assert_true(names.contains("SWITCH"))
  assert_true(names.contains("MAKESWITCHBLOCK"))
  // SWITCH: 2 constant constructors, 1 block (the accumulator)
  let code = tp.tp_code
  let mut found = false
  for i in 0..<(code.length() - 1) {
    if code[i] == @kernel.OP_SWITCH && code[i + 1] == (1 | (2 << 8)) {
      found = true
    }
  }
  assert_true(found)
  // the switch annotation and the inductive of the return type are
  // relocations
  let relocs = pl.reloc_infos.map(r => @kernel.reloc_to_reloc(tp.tp_reloc, r))
  assert_true(relocs.iter().any(r => r is Reloc_annot({ tailcall: true, .. })))
  assert_true(
    relocs.iter().any(r => r is Reloc_const(Const_ind(i)) && i == vmc_bool_ind),
  )
}

///|
test "vm compile: fixpoint on nat" {
  let env = vmc_env()
  let s = @kernel.mk_construct({ ind: vmc_nat_ind, idx: 2, })
  let case_ = @kernel.Constr::Case(
    {
      ind: vmc_nat_ind,
      npar: 0,
      cstr_ndecls: [0, 1],
      cstr_nargs: [0, 1],
      style: MatchStyle,
    },
    @kernel.empty_instance,
    [],
    { names: [@kernel.anon_relevant()], body: vmc_nat, relevance: Relevant, },
    NoInvert,
    Rel(2),
    [
      { names: [], body: Rel(1), },
      { names: [vmc_na("p")], body: App(s, [App(Rel(4), [Rel(1), Rel(2)])]), },
    ],
  )
  let body = @kernel.Constr::Lambda(
    vmc_na("n"),
    vmc_nat,
    Lambda(vmc_na("m"), vmc_nat, case_),
  )
  let plus = @kernel.Constr::Fix({
    recindxs: [0],
    index: 0,
    decl: {
      names: [vmc_na("plus")],
      types: [Prod(vmc_na("n"), vmc_nat, Prod(vmc_na("m"), vmc_nat, vmc_nat))],
      bodies: [body],
    },
  })
  let (_, tp, _) = vmc_compile(env, plus)
  let names = vmc_decode(tp)
  assert_true(names.contains("CLOSUREREC"))
  assert_true(names.contains("GRABREC"))
  assert_true(names.contains("SWITCH"))
  assert_true(names.contains("MAKEBLOCK1"))
  // CLOSUREREC 1 nfv=0 init=0 type body
  let i = tp.tp_code.iter().take_while(w => w != @kernel.OP_CLOSUREREC).count()
  assert_eq(tp.tp_code[i + 1], 1)
  assert_eq(tp.tp_code[i + 2], 0)
  assert_eq(tp.tp_code[i + 3], 0)
}

///|
test "vm compile: primitive int63 add" {
  let env = vmc_env()
  let int_t = @kernel.Constr::Const(vmc_kn("int"), @kernel.empty_instance)
  // fun x : int => add x 1
  let t = @kernel.Constr::Lambda(
    vmc_na("x"),
    int_t,
    App(Const(vmc_kn("add"), @kernel.empty_instance), [Rel(1), Int(1L)]),
  )
  let (_, tp, pl) = vmc_compile(env, t)
  let names = vmc_decode(tp)
  assert_true(names.contains("CHECKADDINT63"))
  let code = tp.tp_code
  let i = code.iter().take_while(w => w != @kernel.OP_CHECKADDINT63).count()
  // the operand of CHECKADDINT63 is the relocation of the primitive constant
  assert_true(tp.tp_pos.contains(i + 1))
  match @kernel.reloc_to_reloc(tp.tp_reloc, pl.reloc_infos[code[i + 1]]) {
    Reloc_getglobal(kn) => assert_true(kn.user_equal(vmc_kn("add")))
    _ => fail("CHECKADDINT63 operand")
  }
  // patching replaces each relocation by the callback's value
  let (ptr, _) = @kernel.patch((tp, pl), r => {
    match r {
      Reloc_getglobal(_) => 4242
      _ => 7
    }
  })
  assert_eq(@kernel.vm_code()[ptr + i + 1], 4242)
}

///|
test "vm compile: constants, aliases and nested compilation" {
  let env = vmc_env()
  let o = @kernel.mk_construct({ ind: vmc_nat_ind, idx: 1, })
  let id_ty = @kernel.Constr::Prod(vmc_na("n"), vmc_nat, vmc_nat)
  let id_body = @kernel.Constr::Lambda(vmc_na("n"), vmc_nat, Rel(1))
  let id_kn = vmc_kn("id_nat")
  let id2_kn = vmc_kn("id_nat2")
  let id_cb = vmc_cb(Def(id_body), id_ty)
  let id2_cb = vmc_cb(Def(Const(id_kn, @kernel.empty_instance)), id_ty)
  let env = env.add_constant(id_kn, id_cb).add_constant(id2_kn, id2_cb)
  let sigma = @kernel.empty_evars(env)
  match @kernel.constant_body_code(env, sigma, id2_kn, id2_cb) {
    BCalias(kn) => assert_true(kn.user_equal(id_kn))
    _ => fail("id_nat2 should be an alias")
  }
  let code1 = @kernel.constant_body_code(env, sigma, id_kn, id_cb)
  match code1 {
    BCdefined(mask, tp, _) => {
      assert_eq(mask, [])
      ignore(vmc_decode(tp))
    }
    _ => fail("id_nat should be compiled")
  }
  // cached for the same body
  assert_true(
    physical_equal(code1, @kernel.constant_body_code(env, sigma, id_kn, id_cb)),
  )
  // a term using the alias compiles to a GETGLOBAL of the aliased constant
  let (_, tp, pl) = vmc_compile(
    env,
    App(Const(id2_kn, @kernel.empty_instance), [o]),
  )
  ignore(vmc_decode(tp))
  let relocs = pl.reloc_infos.map(r => @kernel.reloc_to_reloc(tp.tp_reloc, r))
  assert_true(relocs.iter().any(r => r is Reloc_getglobal(_)))
  let alias_code : @kernel.BodyCode = @kernel.compile_alias(id2_kn)
  assert_true(alias_code is BCalias(_))
}

///|
test "vm compile: long let chain and application spine" {
  let env = vmc_env()
  let o = @kernel.mk_construct({ ind: vmc_nat_ind, idx: 1, })
  let s = @kernel.mk_construct({ ind: vmc_nat_ind, idx: 2, })
  // fun x => let y1 := S x in ... let yn := S y(n-1) in yn
  let n = 300
  let mut body = @kernel.Constr::Rel(1)
  for _ in 0..<n {
    body = LetIn(vmc_na("y"), App(s, [Rel(1)]), vmc_nat, body)
  }
  let t = @kernel.Constr::Lambda(vmc_na("x"), vmc_nat, body)
  let (_, tp, _) = vmc_compile(env, t)
  ignore(vmc_decode(tp))
  // f O O ... O with 50 arguments (a variable function)
  let args = Array::make(50, o)
  let t = @kernel.Constr::Lambda(vmc_na("f"), @kernel.mk_set, App(Rel(1), args))
  let (_, tp, _) = vmc_compile(env, t)
  let names = vmc_decode(tp)
  assert_true(names.contains("APPTERM"))
}
