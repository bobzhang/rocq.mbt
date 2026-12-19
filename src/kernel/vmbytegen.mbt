// Port of kernel/vmbytegen.ml: the compilation of lambda terms
// (vmlambda.mbt) into bytecode instructions (vmbytecodes.mbt), emitted by
// vmemitcodes.mbt.
//
// See the upstream file for the representation of function environments,
// of mutual fixpoints and of mutual cofixpoints, which this port keeps.
//
// The compilation functions recurse on the structure of the lambda term
// as upstream does (the depth of the recursion is the depth of the term,
// whose application spines are flattened by Genlambda); their mutual calls
// in tail position ([compile_lam] -> [comp_app] -> [comp_args] ->
// [compile_lam], ...) go down the term, so no per-step mutual tail
// recursion over unbounded data remains. The loops over instruction lists
// ([discard_dead_code], [make_branch_2], [is_tailcall], [add_pop]) are
// self tail recursive (or loops).
//
// Evaluation order: OCaml evaluates the arguments of an application from
// right to left, and the compilation functions have effects (labels, new
// free variables of the enclosing closure); the port keeps the upstream
// order (e.g. in [comp_app] the function is compiled before the arguments,
// in [compile_fv] the last free variable first).
//
// Deviations:
// - [Fv_elem.compare] is the [Compare] instance of [FvElem]
//   (vmbytecodes.mbt); [FvMap] is an immutable [@sorted_map.SortedMap].
// - The records [vm_env], [comp_env] and [glob_env] are [VmFvEnv],
//   [CompEnv] and [GlobEnv]; [uinstance] is [VmUInstance] with
//   constructors [UInstGlobal] and [UInstBound] (upstream [Global] and
//   [Bound]); [argument] is [VmArgument].
// - [get_alias] is [vm_get_alias]: the VM code of constants is not stored
//   in their declaration but computed on demand by [constant_body_code]
//   (vmlibrary.mbt), which it reads instead of [cb.const_body_code]. It
//   and [compile_constant_body] take the evar map of the caller, which
//   gives the private constants of a proof (upstream compiles them in the
//   safe environment where the previous ones are pushed).
// - [compile ~share ~fail_on_error] is [vm_compile(share~, fail_on_error~,
//   ...)] (to avoid clashes in the flat kernel package); the profiling
//   wrapper ([NewProfile.profile "vm_compile"]) is not ported.
// - [rocq_subst_instance] (an OCaml callback registered for the C
//   interpreter) is not registered: the interpreter port calls
//   [subst_instance_instance] directly.
// - Primitive arrays are not OCaml blocks ([VArray] in vmvalues.mbt), so
//   the blocks that [Genlambda.unsafe_mkPArray] builds with the memory
//   layout of [Parray.t] are always followed by [CAML_Arraycopy] (upstream:
//   only for the [unsafe_mkPArray_val] blob), whose implementation in the
//   interpreter turns such a block into a fresh primitive array.
// - The [assert]s are aborts.

// Compilation of variables + computing free variables ------------------------

///|
/// Vmbytegen.fv_or_univ
priv enum FvOrUniv {
  FUniv
  FV(FvElem)
}

///|
/// Vmbytegen.vm_env: the free variables of a closure.
priv struct VmFvEnv {
  /// length of the list [n]
  size : Int32
  /// [fvn; ... ;fv1]
  fv_rev : @list.List[FvOrUniv]
  /// reverse mapping
  fv_fwd : @sorted_map.SortedMap[FvElem, Int32]
  /// position of the universe instance
  fv_unv : Int32?
}

///|
/// Vmbytegen.comp_env
priv struct CompEnv {
  /// arity of the current function, 0 if none
  arity : Int32
  /// is the toplevel instance on the stack; universes are always at the
  /// bottom
  toplevel_univs : Bool
  /// number of variables on the stack
  nb_stack : Int32
  /// position in the stack
  in_stack : @clib.Range[Int32]
  /// instruction to access mutually-defined functions
  pos_rec : Array[Instruction]
  offset : Int32
  /// the free variables of the expression
  in_env : Ref[VmFvEnv]
  /// maximal stack size reached during the current function body. Used to
  /// reallocate the stack if we lack space.
  max_stack_size : Ref[Int32]
}

///|
/// Vmbytegen.uinstance
priv enum VmUInstance {
  /// Treat all levels as globally bound
  UInstGlobal
  /// Size of the local universe instance
  UInstBound(Int32, Int32)
}

///|
/// Vmbytegen.glob_env
priv struct GlobEnv {
  env : Env
  uinstance : VmUInstance
  /// code of closures
  mut fun_code : @list.List[Instruction]
}

///|
/// Vmbytegen.push_fun
fn push_fun(env : GlobEnv, c : @list.List[Instruction]) -> Unit {
  env.fun_code = env.fun_code.prepend(Ksequence(c))
}

///|
/// Vmbytegen.Config.stack_threshold (see byterun/rocq_memory.h)
let vm_stack_threshold : Int32 = 256

///|
/// Vmbytegen.Config.stack_safety_margin
let vm_stack_safety_margin : Int32 = 15

///|
/// Vmbytegen.argument
priv enum VmArgument {
  ArgLambda(Lambda[(Int32, Value)])
  ArgInstance(Instance)
}

///|
/// Vmbytegen.empty_fv
fn empty_fv() -> VmFvEnv {
  {
    size: 0,
    fv_rev: @list.List([]),
    fv_fwd: @sorted_map.SortedMap([]),
    fv_unv: None,
  }
}

///|
/// Vmbytegen.push_fv
fn push_fv(d : FvElem, e : VmFvEnv) -> VmFvEnv {
  {
    size: e.size + 1,
    fv_rev: e.fv_rev.prepend(FV(d)),
    fv_fwd: e.fv_fwd.insert(d, e.size),
    fv_unv: e.fv_unv,
  }
}

///|
/// Vmbytegen.fv
fn comp_fv(r : CompEnv) -> VmFvEnv {
  r.in_env.val
}

///|
/// Vmbytegen.empty_comp_env
fn empty_comp_env() -> CompEnv {
  {
    arity: 0,
    toplevel_univs: false,
    nb_stack: 0,
    in_stack: @clib.Range::empty(),
    pos_rec: [],
    offset: 0,
    in_env: Ref(empty_fv()),
    max_stack_size: Ref(0),
  }
}

///|
/// Vmbytegen.set_max_stack_size
fn set_max_stack_size(cenv : CompEnv, stack_size : Int32) -> Unit {
  if stack_size > cenv.max_stack_size.val {
    cenv.max_stack_size.val = stack_size
  }
}

///|
/// Vmbytegen.ensure_stack_capacity
fn ensure_stack_capacity(
  cenv : CompEnv,
  code : @list.List[Instruction],
) -> @list.List[Instruction] {
  let used_safe = cenv.max_stack_size.val + vm_stack_safety_margin
  if used_safe > vm_stack_threshold {
    code.prepend(Kensurestackcapacity(used_safe))
  } else {
    code
  }
}

// Creation functions for comp_env --------------------------------------------

///|
/// Vmbytegen.add_param
fn add_param(
  n : Int32,
  sz : Int32,
  l : @clib.Range[Int32],
) -> @clib.Range[Int32] {
  let mut n = n
  let mut l = l
  while n != 0 {
    l = @clib.Range::cons(n + sz, l)
    n = n - 1
  }
  l
}

///|
/// Vmbytegen.comp_env_fun
fn comp_env_fun(univs~ : Bool = false, arity : Int32) -> CompEnv {
  {
    arity,
    toplevel_univs: univs,
    nb_stack: arity,
    in_stack: add_param(arity, 0, @clib.Range::empty()),
    pos_rec: [],
    offset: 0,
    in_env: Ref(empty_fv()),
    max_stack_size: Ref(0),
  }
}

///|
/// Vmbytegen.comp_env_fix_type
fn comp_env_fix_type(rfv : Ref[VmFvEnv]) -> CompEnv {
  {
    arity: 0,
    toplevel_univs: false,
    nb_stack: 0,
    in_stack: @clib.Range::empty(),
    pos_rec: [],
    offset: 0,
    in_env: rfv,
    max_stack_size: Ref(0),
  }
}

///|
/// Vmbytegen.comp_env_fix
fn comp_env_fix(ndef : Int32, arity : Int32, rfv : Ref[VmFvEnv]) -> CompEnv {
  {
    arity,
    toplevel_univs: false,
    nb_stack: arity,
    in_stack: add_param(arity, 0, @clib.Range::empty()),
    pos_rec: Array::makei(ndef, i => Koffsetclosure(i)),
    offset: 0,
    in_env: rfv,
    max_stack_size: Ref(0),
  }
}

///|
/// Vmbytegen.comp_env_cofix_type
fn comp_env_cofix_type(ndef : Int32, rfv : Ref[VmFvEnv]) -> CompEnv {
  {
    arity: 0,
    toplevel_univs: false,
    nb_stack: 0,
    in_stack: @clib.Range::empty(),
    pos_rec: [],
    offset: ndef,
    in_env: rfv,
    max_stack_size: Ref(0),
  }
}

///|
/// Vmbytegen.comp_env_cofix
fn comp_env_cofix(ndef : Int32, arity : Int32, rfv : Ref[VmFvEnv]) -> CompEnv {
  {
    arity,
    toplevel_univs: false,
    nb_stack: arity,
    in_stack: add_param(arity, 0, @clib.Range::empty()),
    pos_rec: Array::makei(ndef, i => Kenvacc(ndef - 1 - i)),
    offset: ndef,
    in_env: rfv,
    max_stack_size: Ref(0),
  }
}

///|
/// Vmbytegen.push_param: add function parameters on the stack
fn push_param(n : Int32, sz : Int32, r : CompEnv) -> CompEnv {
  { ..r, nb_stack: r.nb_stack + n, in_stack: add_param(n, sz, r.in_stack), }
}

///|
/// Vmbytegen.push_local: add a new variable on the stack at position [sz]
fn push_local(sz : Int32, r : CompEnv) -> CompEnv {
  {
    ..r,
    nb_stack: r.nb_stack + 1,
    in_stack: @clib.Range::cons(sz + 1, r.in_stack),
  }
}

// Compilation of variables -----------------------------------------------------

///|
/// Vmbytegen.find_at
fn find_at(fv : FvElem, env : VmFvEnv) -> Int32? {
  env.fv_fwd.get(fv)
}

///|
/// Vmbytegen.pos_named
fn pos_named(id : String, r : CompEnv) -> Instruction {
  let env = r.in_env.val
  let cid = FVnamed(id)
  match find_at(cid, env) {
    Some(p) => Kenvacc(r.offset + p)
    None => {
      let pos = env.size
      r.in_env.val = push_fv(cid, env)
      Kenvacc(r.offset + pos)
    }
  }
}

///|
/// Vmbytegen.pos_rel
fn pos_rel(i : Int32, r : CompEnv, sz : Int32) -> Instruction {
  if i <= r.nb_stack {
    Kacc(sz - r.in_stack.get(i - 1))
  } else {
    let i = i - r.nb_stack
    let nb_rec = r.pos_rec.length()
    if i <= nb_rec {
      r.pos_rec[i - 1]
    } else {
      let i = i - nb_rec
      let db = FVrel(i)
      let env = r.in_env.val
      match find_at(db, env) {
        Some(p) => Kenvacc(r.offset + p)
        None => {
          let pos = env.size
          r.in_env.val = push_fv(db, env)
          Kenvacc(r.offset + pos)
        }
      }
    }
  }
}

///|
/// Vmbytegen.pos_instance
fn pos_instance(r : CompEnv, sz : Int32) -> Instruction {
  // Compilation of a universe variable can happen either at toplevel (the
  // current closure correspond to a constant and has local universes) or in
  // a local closure (which has no local universes).
  if r.toplevel_univs {
    // Universe variables are represented by De Bruijn levels (not indices),
    // starting at 0. The shape of the stack will be [v1|..|vn|inst|arg1..argp]
    // with size = n + p + 1, and p = r.arity. So Kacc (sz - r.arity - 1) will
    // access the instance.
    Kacc(sz - r.arity - 1)
  } else {
    let env = r.in_env.val
    let pos = match env.fv_unv {
      None => {
        let pos = env.size
        let env = {
          size: pos + 1,
          fv_rev: env.fv_rev.prepend(FUniv),
          fv_fwd: env.fv_fwd,
          fv_unv: Some(pos),
        }
        r.in_env.val = env
        pos
      }
      Some(p) => p
    }
    Kenvacc(r.offset + pos)
  }
}

///|
fn vm_quality_var_index(q : Quality) -> Int32? {
  match q {
    QVar(v) => v.var_index()
    _ => None
  }
}

///|
/// Vmbytegen.is_toplevel_inst
fn is_toplevel_inst(env : GlobEnv, u : Instance) -> Bool {
  match env.uinstance {
    UInstGlobal => false
    UInstBound(qlen, ulen) => {
      if !eq_sizes((qlen, ulen), u.length()) {
        return false
      }
      for i, q in u.quals {
        if vm_quality_var_index(q) != Some(i) {
          return false
        }
      }
      for i, l in u.univs {
        if l.var_index() != Some(i) {
          return false
        }
      }
      true
    }
  }
}

///|
/// The [check] of [is_closed_inst] and [is_closed_sort].
fn vm_check_closed(len : Int32, j : Int32?) -> Bool {
  match j {
    None => true
    Some(j) => {
      guard j < len else { abort("Vmbytegen.is_closed") }
      false
    }
  }
}

///|
/// Vmbytegen.is_closed_inst
fn is_closed_inst(env : GlobEnv, u : Instance) -> Bool {
  match env.uinstance {
    UInstGlobal => true
    UInstBound(qlen, ulen) =>
      u.quals.iter().all(q => vm_check_closed(qlen, vm_quality_var_index(q))) &&
      u.univs.iter().all(l => vm_check_closed(ulen, l.var_index()))
  }
}

///|
/// Vmbytegen.is_closed_sort
fn is_closed_sort(env : GlobEnv, s : Sort) -> Bool {
  match env.uinstance {
    UInstGlobal => true
    UInstBound(qlen, ulen) =>
      match s {
        Set | Prop | SProp => true
        Type(u) | GSort(_, u) =>
          u.for_all(e => vm_check_closed(ulen, e.0.var_index()))
        VSort(q, u) =>
          vm_check_closed(qlen, q.var_index()) &&
          u.for_all(e => vm_check_closed(ulen, e.0.var_index()))
      }
  }
}

// Examination of the continuation -----------------------------------------------

///|
/// Vmbytegen.discard_dead_code: discard all instructions up to the next
/// label. This function is to be applied to the continuation before adding
/// a non-terminating instruction (branch, raise, return, appterm) in front
/// of it.
fn discard_dead_code(c : @list.List[Instruction]) -> @list.List[Instruction] {
  let mut c = c
  while true {
    match c {
      Empty => return c
      More(Klabel(_) | Krestart, ..) => return c
      More(_, tail=cont) => c = cont
    }
  }
  c
}

///|
/// Vmbytegen.label_code: return a label to the beginning of the given
/// continuation. If the sequence starts with a branch, use the target of
/// that branch as the label, thus avoiding a jump to a jump.
fn label_code(
  cont : @list.List[Instruction],
) -> (Int32, @list.List[Instruction]) {
  match cont {
    More(Klabel(lbl), ..) => (lbl, cont)
    More(Kbranch(lbl), ..) => (lbl, cont)
    _ => {
      let lbl = label_create()
      (lbl, cont.prepend(Klabel(lbl)))
    }
  }
}

///|
/// Vmbytegen.make_branch_2
fn make_branch_2(
  lbl : Int32?,
  n : Int32,
  cont : @list.List[Instruction],
  c : @list.List[Instruction],
) -> (Instruction, @list.List[Instruction]) {
  let mut n = n
  let mut c = c
  while true {
    match c {
      More(Kreturn(m), ..) => return (Kreturn(n + m), cont)
      More(Klabel(_), tail=c1) => c = c1
      More(Kpop(m), tail=c1) => {
        n = n + m
        c = c1
      }
      _ =>
        match lbl {
          Some(lbl) => return (Kbranch(lbl), cont)
          None => {
            let lbl = label_create()
            return (Kbranch(lbl), cont.prepend(Klabel(lbl)))
          }
        }
    }
  }
  abort("unreachable")
}

///|
/// Vmbytegen.make_branch: return a branch to the continuation. That is, an
/// instruction that, when executed, branches to the continuation or performs
/// what the continuation performs. We avoid generating branches to returns.
fn make_branch(
  cont : @list.List[Instruction],
) -> (Instruction, @list.List[Instruction]) {
  match cont {
    More(Kbranch(_) as branch, ..) => (branch, cont)
    More(Kreturn(_) as return_, ..) => (return_, cont)
    More(Klabel(lbl), ..) => make_branch_2(Some(lbl), 0, cont, cont)
    _ => make_branch_2(None, 0, cont, cont)
  }
}

///|
/// Vmbytegen.is_tailcall: check if we're in tailcall position
fn is_tailcall(c : @list.List[Instruction]) -> Int32? {
  let mut c = c
  while true {
    match c {
      More(Kreturn(k), ..) => return Some(k)
      More(Klabel(_), tail=c1) => c = c1
      _ => return None
    }
  }
  None
}

///|
/// Vmbytegen.add_pop: add a Kpop n instruction in front of a continuation
fn add_pop(n : Int32, c : @list.List[Instruction]) -> @list.List[Instruction] {
  let mut n = n
  let mut c = c
  while true {
    match c {
      More(Kpop(m), tail=cont) => {
        n = n + m
        c = cont
      }
      More(Kreturn(m), tail=cont) => return cont.prepend(Kreturn(n + m))
      _ => return if n == 0 { c } else { c.prepend(Kpop(n)) }
    }
  }
  c
}

///|
/// Vmbytegen.add_grab
fn add_grab(
  arity : Int32,
  lbl : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] {
  guard arity >= 1 else { abort("Vmbytegen.add_grab") }
  if arity == 1 {
    cont.prepend(Klabel(lbl))
  } else {
    cont.prepend(Kgrab(arity - 1)).prepend(Klabel(lbl)).prepend(Krestart)
  }
}

///|
/// Vmbytegen.add_grabrec
fn add_grabrec(
  rec_arg : Int32,
  arity : Int32,
  lbl : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] {
  // Genlambda ensures that fixpoints are expanded enough
  guard rec_arg < arity else { abort("Vmbytegen.add_grabrec") }
  if arity == 1 {
    cont.prepend(Krestart).prepend(Kgrabrec(0)).prepend(Klabel(lbl))
  } else {
    cont
    .prepend(Kgrab(arity - 1))
    .prepend(Krestart)
    .prepend(Kgrabrec(rec_arg))
    .prepend(Klabel(lbl))
    .prepend(Krestart)
  }
}

///|
/// Vmbytegen.cont_cofix: continuation of a cofix
fn cont_cofix(arity : Int32) -> @list.List[Instruction] {
  @list.List(
    // accu = res
    // stk  = ai::args::ra::...
    // ai   = [At|accumulate|envofs|[Cfx_t|fcofix]|args]
    [
      Kpush,
      Kpush, // stk = res::res::ai::args::ra::...
      Kacc(2),
      Kfield(2),
      Kfield(0),
      Kmakeblock(2, COFIX_EVALUATED_TAG),
      Kpush, // stk = [Cfxe_t|fcofix|res]::res::ai::args::ra::...
      Kacc(2),
      Ksetfield(2), // ai = [At|accumulate|envofs|[Cfxe_t|fcofix|res]|args]
      // stk = res::ai::args::ra::...
      Kacc(0), // accu = res
      Kreturn(arity + 2),
    ],
  )
}

// Compilation of constructors and inductive types --------------------------------

// If [tag] hits the OCaml limitation for non constant constructors, we
// switch to another representation for the remaining constructors:
// [last_variant_tag|tag - Obj.last_non_constant_constructor_tag|args]
//
// We subtract Obj.last_non_constant_constructor_tag for efficiency of match
// interpretation.

///|
/// Vmbytegen.nest_block
fn nest_block(
  tag : Int32,
  arity : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] {
  cont
  .prepend(Kmakeblock(arity + 1, LAST_NON_CONSTANT_CONSTRUCTOR_TAG))
  .prepend(Kconst(Const_b0(tag - LAST_NON_CONSTANT_CONSTRUCTOR_TAG)))
}

///|
/// Vmbytegen.code_makeblock
fn code_makeblock(
  cenv : CompEnv,
  stack_size~ : Int32,
  arity~ : Int32,
  tag~ : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] {
  if tag < LAST_NON_CONSTANT_CONSTRUCTOR_TAG {
    cont.prepend(Kmakeblock(arity, tag))
  } else {
    set_max_stack_size(cenv, stack_size + 1)
    nest_block(tag, arity, cont).prepend(Kpush)
  }
}

///|
/// Vmbytegen.compile_structured_constant
fn compile_structured_constant(
  cenv : CompEnv,
  sc : StructuredConstant,
  sz : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] {
  set_max_stack_size(cenv, sz)
  cont.prepend(Kconst(sc))
}

///|
/// Vmbytegen.comp_args: compiling application
fn[B] comp_args(
  comp_expr : (CompEnv, B, Int32, @list.List[Instruction]) -> @list.List[
    Instruction,
  ] raise @clib.NotFound,
  cenv : CompEnv,
  args : Array[B],
  sz : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] raise @clib.NotFound {
  let nargs_m_1 = args.length() - 1
  let mut c = comp_expr(cenv, args[0], sz + nargs_m_1, cont)
  for i in 1..<=nargs_m_1 {
    c = comp_expr(cenv, args[i], sz + nargs_m_1 - i, c.prepend(Kpush))
  }
  c
}

///|
/// Vmbytegen.comp_app
fn[A, B] comp_app(
  comp_fun : (CompEnv, A, Int32, @list.List[Instruction]) -> @list.List[
    Instruction,
  ] raise @clib.NotFound,
  comp_arg : (CompEnv, B, Int32, @list.List[Instruction]) -> @list.List[
    Instruction,
  ] raise @clib.NotFound,
  cenv : CompEnv,
  f : A,
  args : Array[B],
  sz : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] raise @clib.NotFound {
  let nargs = args.length()
  if nargs == 0 {
    comp_fun(cenv, f, sz, cont)
  } else {
    match is_tailcall(cont) {
      Some(k) => {
        let c = comp_fun(
          cenv,
          f,
          sz + nargs,
          discard_dead_code(cont).prepend(Kappterm(nargs, k + nargs)),
        )
        comp_args(comp_arg, cenv, args, sz, c.prepend(Kpush))
      }
      None =>
        if nargs <= 4 {
          let c = comp_fun(
            cenv,
            f,
            sz + nargs,
            cont.prepend(Kshort_apply(nargs)),
          )
          comp_args(comp_arg, cenv, args, sz, c.prepend(Kpush))
        } else {
          let (lbl, cont1) = label_code(cont)
          let c = comp_fun(
            cenv,
            f,
            sz + 3 + nargs,
            cont1.prepend(Kapply(nargs)),
          )
          comp_args(comp_arg, cenv, args, sz + 3, c.prepend(Kpush)).prepend(
            Kpush_retaddr(lbl),
          )
        }
    }
  }
}

// Compiling free variables ---------------------------------------------------------

///|
/// Vmbytegen.compile_fv_elem
fn compile_fv_elem(
  cenv : CompEnv,
  fv : FvOrUniv,
  sz : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] {
  match fv {
    FV(FVrel(i)) => cont.prepend(pos_rel(i, cenv, sz))
    FV(FVnamed(id)) => cont.prepend(pos_named(id, cenv))
    FUniv => cont.prepend(pos_instance(cenv, sz))
  }
}

///|
/// Vmbytegen.compile_fv. Upstream's recursion compiles the last element
/// first (right-to-left evaluation of arguments); so does this loop.
fn compile_fv(
  cenv : CompEnv,
  l : @list.List[FvOrUniv],
  sz : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] {
  let elems = l.to_array()
  let n = elems.length()
  if n == 0 {
    return cont
  }
  set_max_stack_size(cenv, sz + n - 1 + 1)
  let mut c = compile_fv_elem(cenv, elems[n - 1], sz + n - 1, cont)
  for i = n - 2; i >= 0; i = i - 1 {
    c = compile_fv_elem(cenv, elems[i], sz + i, c.prepend(Kpush))
  }
  c
}

// Compiling constants ----------------------------------------------------------------

///|
/// Vmbytegen.get_alias: the constant whose code is used for [kn],
/// following the aliases of the VM code (computed by [constant_body_code]
/// rather than read from [cb.const_body_code]).
fn vm_get_alias(
  env : Env,
  sigma : GenlambdaEvars,
  kn : Constant,
) -> Constant raise {
  let mut kn = kn
  while true {
    let cb = lookup_constant_handler(env, sigma.evars_val, kn)
    match constant_body_code(env, sigma, kn, cb) {
      BCalias(kn1) => kn = kn1
      _ => return kn
    }
  }
  kn
}

///|
/// Vmbytegen.get_caml_prim: some primitives are not implemented natively by
/// the VM, but calling OCaml code instead
fn get_caml_prim(op : CPrimitive) -> CamlPrim? {
  match op {
    Arraymake => Some(CAML_Arraymake)
    Arrayget => Some(CAML_Arrayget)
    Arraydefault => Some(CAML_Arraydefault)
    Arrayset => Some(CAML_Arrayset)
    Arraycopy => Some(CAML_Arraycopy)
    Arraylength => Some(CAML_Arraylength)
    Stringmake => Some(CAML_Stringmake)
    Stringlength => Some(CAML_Stringlength)
    Stringget => Some(CAML_Stringget)
    Stringsub => Some(CAML_Stringsub)
    Stringcat => Some(CAML_Stringcat)
    Stringcompare => Some(CAML_Stringcompare)
    _ => None
  }
}

///|
/// Vmbytegen.compile_lam ([sz] is the size of the local stack)
fn compile_lam(
  env : GlobEnv,
  cenv : CompEnv,
  lam : Lambda[(Int32, Value)],
  sz : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] raise @clib.NotFound {
  set_max_stack_size(cenv, sz)
  match lam.node {
    Lrel(_, i) => cont.prepend(pos_rel(i, cenv, sz))
    Lint(i) => compile_structured_constant(cenv, Const_b0(i), sz, cont)
    Lval(v) =>
      compile_structured_constant(cenv, Const_val(get_lval(v)), sz, cont)
    Luint(i) => compile_structured_constant(cenv, Const_uint(i), sz, cont)
    Lfloat(f) => compile_structured_constant(cenv, Const_float(f), sz, cont)
    Lstring(s) => compile_structured_constant(cenv, Const_string(s), sz, cont)
    Lproj(p, arg) => compile_lam(env, cenv, arg, sz, cont.prepend(Kproj(p.arg)))
    Lvar(id) =>
      // Environ.named_body raises Not_found on an unbound variable
      match env.env.lookup_named(id) {
        None => raise @clib.NotFound
        Some(d) =>
          match d.get_value() {
            None => compile_structured_constant(cenv, Const_var(id), sz, cont)
            Some(_) => cont.prepend(pos_named(id, cenv))
          }
      }
    Levar(evk, args) =>
      if args.is_empty() {
        compile_structured_constant(cenv, Const_evar(evk), sz, cont)
      } else {
        // Arguments are reversed in evar instances
        let args = args.copy()
        args.rev_in_place()
        comp_app(
          (cenv, sc, sz, cont) => {
            compile_structured_constant(cenv, sc, sz, cont)
          },
          (cenv, l, sz, cont) => compile_lam(env, cenv, l, sz, cont),
          cenv,
          Const_evar(evk),
          args,
          sz,
          cont,
        )
      }
    Lconst(kn, u) => compile_constant(env, cenv, kn, u, [], sz, cont)
    Lind(ind, u) =>
      if u.is_empty() {
        compile_structured_constant(cenv, Const_ind(ind), sz, cont)
      } else {
        comp_app(
          (cenv, sc, sz, cont) => {
            compile_structured_constant(cenv, sc, sz, cont)
          },
          (cenv, u, sz, cont) => compile_instance(env, cenv, u, sz, cont),
          cenv,
          Const_ind(ind),
          [u],
          sz,
          cont,
        )
      }
    Lsort(s) => {
      // We represent universes as a global constant with local universes
      // passed as the local universe instance, where we will substitute
      // (after evaluation) [Var 0,...,Var n] with values of [arg0,...,argn]
      let compile_instance = (
        cenv : CompEnv,
        _u : Unit,
        sz : Int32,
        cont : @list.List[Instruction],
      ) => {
        set_max_stack_size(cenv, sz)
        cont.prepend(pos_instance(cenv, sz))
      }
      if is_closed_sort(env, s) {
        compile_structured_constant(cenv, Const_sort(s), sz, cont)
      } else {
        comp_app(
          (cenv, sc, sz, cont) => {
            compile_structured_constant(cenv, sc, sz, cont)
          },
          (cenv, u, sz, cont) => compile_instance(cenv, u, sz, cont),
          cenv,
          Const_sort(s),
          [()],
          sz,
          cont,
        )
      }
    }
    Llet(_id, def, body) => {
      let c = compile_lam(
        env,
        push_local(sz, cenv),
        body,
        sz + 1,
        add_pop(1, cont),
      )
      compile_lam(env, cenv, def, sz, c.prepend(Kpush))
    }
    Lprod(dom, codom) => {
      let cont1 = compile_lam(
        env,
        cenv,
        dom,
        sz + 1,
        cont.prepend(Kmakeblock(2, 0)),
      ).prepend(Kpush)
      compile_lam(env, cenv, codom, sz, cont1)
    }
    Llam(ids, body) => {
      let arity = ids.length()
      let r_fun = comp_env_fun(arity)
      let lbl_fun = label_create()
      let cont_fun = compile_lam(
        env,
        r_fun,
        body,
        arity,
        @list.List([Kreturn(arity)]),
      )
      let cont_fun = ensure_stack_capacity(r_fun, cont_fun)
      push_fun(env, add_grab(arity, lbl_fun, cont_fun))
      let fv = comp_fv(r_fun)
      compile_fv(cenv, fv.fv_rev, sz, cont.prepend(Kclosure(lbl_fun, fv.size)))
    }
    Lapp(f, args) =>
      match f.node {
        Lconst(kn, u) => compile_constant(env, cenv, kn, u, args, sz, cont)
        _ =>
          comp_app(
            (cenv, l, sz, cont) => compile_lam(env, cenv, l, sz, cont),
            (cenv, l, sz, cont) => compile_lam(env, cenv, l, sz, cont),
            cenv,
            f,
            args,
            sz,
            cont,
          )
      }
    Lfix(rec_args, _, init, decl) => {
      let types = decl.types
      let bodies = decl.bodies
      let ndef = types.length()
      let rfv = Ref(empty_fv())
      let lbl_types = Array::make(ndef, LABEL_NO)
      let lbl_bodies = Array::make(ndef, LABEL_NO)
      // Compiling types
      for i in 0..<ndef {
        let env_type = comp_env_fix_type(rfv)
        let fcode = compile_lam(env, env_type, types[i], 0, @list.List([Kstop]))
        let fcode = ensure_stack_capacity(env_type, fcode)
        let (lbl, fcode) = label_code(fcode)
        lbl_types[i] = lbl
        push_fun(env, fcode)
      }
      // Compiling bodies
      for i in 0..<ndef {
        let (params, body) = decompose_llam(bodies[i])
        let arity = params.length()
        let env_body = comp_env_fix(ndef, arity, rfv)
        let cont1 = compile_lam(
          env,
          env_body,
          body,
          arity,
          @list.List([Kreturn(arity)]),
        )
        let cont1 = ensure_stack_capacity(env_body, cont1)
        let lbl = label_create()
        lbl_bodies[i] = lbl
        let fcode = add_grabrec(rec_args[i], arity, lbl, cont1)
        push_fun(env, fcode)
      }
      let fv = rfv.val
      compile_fv(
        cenv,
        fv.fv_rev,
        sz,
        cont.prepend(Kclosurerec(fv.size, init, lbl_types, lbl_bodies)),
      )
    }
    Lcofix(init, decl) => {
      let types = decl.types
      let bodies = decl.bodies
      let ndef = types.length()
      let lbl_types = Array::make(ndef, LABEL_NO)
      let lbl_bodies = Array::make(ndef, LABEL_NO)
      // Compiling types
      let rfv = Ref(empty_fv())
      for i in 0..<ndef {
        let env_type = comp_env_cofix_type(ndef, rfv)
        let fcode = compile_lam(env, env_type, types[i], 0, @list.List([Kstop]))
        let fcode = ensure_stack_capacity(env_type, fcode)
        let (lbl, fcode) = label_code(fcode)
        lbl_types[i] = lbl
        push_fun(env, fcode)
      }
      // Compiling bodies
      for i in 0..<ndef {
        let (params, body) = decompose_llam(bodies[i])
        let arity = params.length()
        let env_body = comp_env_cofix(ndef, arity, rfv)
        let lbl = label_create()
        // 4 stack slots are needed to update the cofix when forced
        set_max_stack_size(env_body, arity + 4)
        let cont = compile_lam(
          env,
          env_body,
          body,
          arity + 1,
          cont_cofix(arity),
        )
        let cont = ensure_stack_capacity(env_body, cont)
        lbl_bodies[i] = lbl
        push_fun(env, add_grab(arity + 1, lbl, cont))
      }
      let fv = rfv.val
      set_max_stack_size(cenv, sz + fv.size + ndef + 2)
      compile_fv(
        cenv,
        fv.fv_rev,
        sz,
        cont.prepend(Kclosurecofix(fv.size, init, lbl_types, lbl_bodies)),
      )
    }
    Lcase(annot, t, a, branches) =>
      compile_case(env, cenv, annot, t, a, branches, sz, cont)
    Lmakeblock(_, tag, args) => {
      let arity = args.length()
      let cont = code_makeblock(
        cenv,
        stack_size=sz + arity - 1,
        arity~,
        tag~,
        cont,
      )
      if arity == 0 {
        cont
      } else {
        comp_args(
          (cenv, l, sz, cont) => compile_lam(env, cenv, l, sz, cont),
          cenv,
          args,
          sz,
          cont,
        )
      }
    }
    Lparray(args, def) => {
      let (v, cont) = match as_value(share=true, 0, args) {
        None => {
          // build the ocaml array (deviation: the block is turned into a
          // primitive array by the [CAML_Arraycopy] primitive, see the
          // header)
          let lbl = label_create()
          (
            unsafe_mk_parray(args, def),
            cont.prepend(Kcamlprim(CAML_Arraycopy, lbl)).prepend(Klabel(lbl)),
          )
        }
        Some(v) => {
          // dump the blob as is, but copy the resulting parray afterwards so
          // that the blob is left untouched by modifications to the
          // resulting parray
          let lbl = label_create()
          let v = unsafe_mk_parray_val(v, def)
          // dummy label, the array will never be an accumulator
          (v, cont.prepend(Kcamlprim(CAML_Arraycopy, lbl)).prepend(Klabel(lbl)))
        }
      }
      compile_lam(env, cenv, v, sz, cont)
    }
    Lprim(kn, u, op, args) =>
      match get_caml_prim(op) {
        Some(cop) => {
          let arity = op.arity()
          let nparams = op.nparams()
          let nargs = arity - nparams
          guard arity == args.length() && arity <= 4 && nargs >= 1 else {
            abort("Vmbytegen.compile_lam: Lprim")
          }
          let (jump, cont) = make_branch(cont)
          let lbl_default = label_create()
          let default = {
            let cont = @list.List([Kshort_apply(arity), jump])
            let cont = compile_get_global(env, cenv, kn, u, sz + arity, cont).prepend(
              Kpush,
            )
            let cont = if nparams == 0 {
              cont
            } else {
              let params = args[0:nparams].to_owned()
              comp_args(
                (cenv, l, sz, cont) => compile_lam(env, cenv, l, sz, cont),
                cenv,
                params,
                sz + nargs,
                cont,
              ).prepend(Kpush)
            }
            cont.prepend(Klabel(lbl_default))
          }
          push_fun(env, default)
          let cont = cont.prepend(Kcamlprim(cop, lbl_default))
          comp_args(
            (cenv, l, sz, cont) => compile_lam(env, cenv, l, sz, cont),
            cenv,
            args[nparams:nparams + nargs].to_owned(),
            sz,
            cont,
          )
        }
        None =>
          comp_args(
            (cenv, l, sz, cont) => compile_lam(env, cenv, l, sz, cont),
            cenv,
            args,
            sz,
            cont.prepend(Kprim(op, (kn, u))),
          )
      }
  }
}

///|
/// The [Lcase] case of Vmbytegen.compile_lam.
fn compile_case(
  env : GlobEnv,
  cenv : CompEnv,
  annot : CaseAnnot,
  t : Lambda[(Int32, Value)],
  a : Lambda[(Int32, Value)],
  branches : LamBranches[(Int32, Value)],
  sz : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] raise @clib.NotFound {
  let ci = annot.ci
  let rtbl = annot.rtbl
  let ind = ci.ind
  let mib = env.env.lookup_mind(ind.mind)
  let oib = mib.mind_packets[ind.idx]
  let lbl_consts = Array::make(oib.mind_nb_constant, LABEL_NO)
  let nallblock = oib.mind_nb_args + 1 // +1 : accumulate
  let nconst = branches.constant_branches.length()
  let nblock = if nallblock < LAST_NON_CONSTANT_CONSTRUCTOR_TAG + 1 {
    nallblock
  } else {
    LAST_NON_CONSTANT_CONSTRUCTOR_TAG + 1
  }
  let lbl_blocks = Array::make(nblock, LABEL_NO)
  let neblock = if nallblock - LAST_NON_CONSTANT_CONSTRUCTOR_TAG > 0 {
    nallblock - LAST_NON_CONSTANT_CONSTRUCTOR_TAG
  } else {
    0
  }
  let lbl_eblocks = Array::make(neblock, LABEL_NO)
  let (branch1, cont) = make_branch(cont)
  // Compilation of the return type
  let ret_env = { ..cenv, max_stack_size: Ref(0), }
  let fcode = compile_lam(env, ret_env, t, sz, @list.List([Kpop(sz), Kstop]))
  let fcode = ensure_stack_capacity(ret_env, fcode)
  let (lbl_typ, fcode) = label_code(fcode)
  push_fun(env, fcode)
  // Compilation of the branches
  let lbl_sw = label_create()
  let (sz_b, branch, is_tailcall) = match branch1 {
    Kreturn(k) => {
      guard k == sz else { abort("Vmbytegen.compile_lam: Lcase") }
      (sz, branch1, true)
    }
    Kbranch(_) => (sz + 3, Kjump, false)
    _ => abort("Vmbytegen.compile_lam: Lcase")
  }
  let cont = discard_dead_code(cont)
  let mut c = cont
  // Perform the extra match if needed (too many block constructors)
  if neblock != 0 {
    let (lbl_b, code_b) = label_code(
      c.prepend(Kswitch(lbl_eblocks, [])).prepend(Kfield(0)).prepend(Kpush),
    )
    lbl_blocks[LAST_NON_CONSTANT_CONSTRUCTOR_TAG] = lbl_b
    c = code_b
  }
  // Compilation of constant branches
  for i = nconst - 1; i >= 0; i = i - 1 {
    let aux = compile_lam(
      env,
      cenv,
      branches.constant_branches[i],
      sz_b,
      c.prepend(branch),
    )
    let (lbl_b, code_b) = label_code(aux)
    lbl_consts[i] = lbl_b
    c = code_b
  }
  // -1 for accu branch
  for i = nallblock - 2; i >= 0; i = i - 1 {
    let tag = i + 1
    let (ids, body) = branches.nonconstant_branches[i]
    let arity = ids.length()
    let code_b = compile_lam(
      env,
      push_param(arity, sz_b, cenv),
      body,
      sz_b + arity,
      add_pop(arity, c.prepend(branch)),
    )
    let code_b = if tag < LAST_NON_CONSTANT_CONSTRUCTOR_TAG {
      set_max_stack_size(cenv, sz_b + arity)
      code_b.prepend(Kpushfields(arity))
    } else {
      set_max_stack_size(cenv, sz_b + arity + 1)
      code_b
      .prepend(Kpop(1))
      .prepend(Kpushfields(arity + 1))
      .prepend(Kpop(1))
      .prepend(Kacc(0))
    }
    let (lbl_b, code_b) = label_code(code_b)
    if tag < LAST_NON_CONSTANT_CONSTRUCTOR_TAG {
      lbl_blocks[tag] = lbl_b
    } else {
      lbl_eblocks[tag - LAST_NON_CONSTANT_CONSTRUCTOR_TAG] = lbl_b
    }
    c = code_b
  }
  let annot : AnnotSwitch = {
    rtbl,
    tailcall: is_tailcall,
    max_stack_size: cenv.max_stack_size.val - sz,
  }
  // Compiling branch for accumulators
  set_max_stack_size(cenv, sz + 3)
  let (lbl_accu, code_accu) = label_code(
    c.prepend(branch).prepend(Kmakeswitchblock(lbl_typ, lbl_sw, annot, sz)),
  )
  lbl_blocks[0] = lbl_accu
  c = code_accu.prepend(Kswitch(lbl_consts, lbl_blocks)).prepend(Klabel(lbl_sw))
  let code_sw = match branch1 {
    // spiwack : branch1 can't be a lbl anymore it's a Branch instead
    Kbranch(lbl) => c.prepend(Kpush_retaddr(lbl))
    _ => c
  }
  compile_lam(env, cenv, a, sz, code_sw)
}

///|
/// Vmbytegen.compile_get_global
fn compile_get_global(
  env : GlobEnv,
  cenv : CompEnv,
  kn : Constant,
  u : Instance,
  sz : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] raise @clib.NotFound {
  set_max_stack_size(cenv, sz)
  if u.is_empty() {
    cont.prepend(Kgetglobal(kn))
  } else {
    comp_app(
      (_, _ : Unit, _, cont : @list.List[Instruction]) => {
        cont.prepend(Kgetglobal(kn))
      },
      (cenv, u, sz, cont) => compile_instance(env, cenv, u, sz, cont),
      cenv,
      (),
      [u],
      sz,
      cont,
    )
  }
}

///|
/// Vmbytegen.compile_instance
fn compile_instance(
  env : GlobEnv,
  cenv : CompEnv,
  u : Instance,
  sz : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] {
  set_max_stack_size(cenv, sz)
  if is_toplevel_inst(env, u) {
    // Optimization: do not reallocate the same instance
    cont.prepend(pos_instance(cenv, sz))
  } else if is_closed_inst(env, u) {
    // Optimization: allocate closed instances globally
    compile_structured_constant(cenv, Const_univ_instance(u), sz, cont)
  } else {
    cont.prepend(Ksubstinstance(u)).prepend(pos_instance(cenv, sz))
  }
}

///|
/// Vmbytegen.compile_constant
fn compile_constant(
  env : GlobEnv,
  cenv : CompEnv,
  kn : Constant,
  u : Instance,
  args : Array[Lambda[(Int32, Value)]],
  sz : Int32,
  cont : @list.List[Instruction],
) -> @list.List[Instruction] raise @clib.NotFound {
  set_max_stack_size(cenv, sz)
  if u.is_empty() {
    // normal compilation
    comp_app(
      (_, _ : Unit, sz, cont) => compile_get_global(env, cenv, kn, u, sz, cont),
      (cenv, l, sz, cont) => compile_lam(env, cenv, l, sz, cont),
      cenv,
      (),
      args,
      sz,
      cont,
    )
  } else {
    let compile_arg = (cenv, constr_or_uni : VmArgument, sz, cont) => {
      match constr_or_uni {
        ArgLambda(t) => compile_lam(env, cenv, t, sz, cont)
        ArgInstance(u) => compile_instance(env, cenv, u, sz, cont)
      }
    }
    let all = Array::makei(args.length() + 1, i => {
      if i == 0 {
        ArgInstance(u)
      } else {
        ArgLambda(args[i - 1])
      }
    })
    comp_app(
      (_, _ : Unit, _, cont : @list.List[Instruction]) => {
        cont.prepend(Kgetglobal(kn))
      },
      compile_arg,
      cenv,
      (),
      all,
      sz,
      cont,
    )
  }
}

///|
/// Vmbytegen.is_univ_copy
fn is_univ_copy(max : (Int32, Int32), u : Instance) -> Bool {
  let (maxq, maxu) = max
  u.quals.length() == maxq &&
  u.quals.mapi((i, q) => vm_quality_var_index(q) == Some(i)).iter().all(b => b) &&
  u.univs.length() == maxu &&
  u.univs.mapi((i, l) => l.var_index() == Some(i)).iter().all(b => b)
}

///|
/// Vmbytegen.dump_bytecode_flag, dump_bytecode
let vmbytegen_dump : (@lib.CDebugFlag, @lib.CDebugT) = @lib.CDebug::create_full(
  name="vmbytecode",
) catch {
  _ => abort("CDebug.create vmbytecode")
}

///|
/// Vmbytegen.dump_bytecode_flag: dump the bytecode after compilation (for
/// debugging purposes).
pub fn dump_bytecode_flag() -> @lib.CDebugFlag {
  vmbytegen_dump.0
}

///|
/// Vmbytegen.dump_bytecodes
fn dump_bytecodes(
  init : @list.List[Instruction],
  code : @list.List[Instruction],
  fvs : @list.List[FvElem],
) -> Unit raise {
  (vmbytegen_dump.1)(() => {
    @lib.str("code =") +
    @lib.fnl() +
    pp_bytecodes(init) +
    @lib.fnl() +
    pp_bytecodes(code) +
    @lib.fnl() +
    @lib.str("fv = ") +
    @lib.prlist_with_sep(() => @lib.str("; "), pp_fv_elem, fvs) +
    @lib.fnl()
  })
}

///|
/// Vmbytegen.skip_suffix: drop the trailing [true]s (the arguments beyond
/// a mask are used).
fn skip_suffix(l : Array[Bool]) -> Array[Bool] {
  let mut n = l.length()
  while n > 0 && l[n - 1] {
    n = n - 1
  }
  l[0:n].to_owned()
}

///|
/// The first Vmbytegen.compile (without the [enable_VM] check and the
/// handling of compile errors).
fn vm_compile_main(
  share~ : Bool,
  uinstance~ : VmUInstance,
  env : Env,
  sigma : GenlambdaEvars,
  c : Constr,
) -> (Array[Bool], ToPatch, Patches) raise {
  reset_label_counter()
  let lam = vm_lambda_of_constr(share~, env, sigma, c)
  let (params, body) = decompose_llam(lam)
  let arity = params.length()
  let mask = {
    let rels = free_rels(body)
    skip_suffix(Array::makei(arity, i => rels.contains(arity - i)))
  }
  let cont = @list.List([Kstop])
  let uclosed = match uinstance {
    UInstGlobal => true
    UInstBound(q, u) => eq_sizes((0, 0), (q, u))
  }
  let (cenv, init_code, fun_code) = if uclosed {
    let cenv = empty_comp_env()
    let env = { env, fun_code: @list.List([]), uinstance, }
    let cont = compile_lam(env, cenv, lam, 0, cont)
    let cont = ensure_stack_capacity(cenv, cont)
    (cenv, cont, env.fun_code)
  } else {
    // We are going to generate a lambda, but merge the universe closure
    // with the function closure if it exists.
    let cenv = empty_comp_env()
    let full_arity = arity + 1
    let r_fun = comp_env_fun(univs=true, arity)
    let lbl_fun = label_create()
    let env = { env, fun_code: @list.List([]), uinstance, }
    let cont_fun = compile_lam(
      env,
      r_fun,
      body,
      full_arity,
      @list.List([Kreturn(full_arity)]),
    )
    let cont_fun = ensure_stack_capacity(r_fun, cont_fun)
    push_fun(env, add_grab(full_arity, lbl_fun, cont_fun))
    let fv = comp_fv(r_fun)
    let init_code = compile_fv(
      cenv,
      fv.fv_rev,
      0,
      cont.prepend(Kclosure(lbl_fun, fv.size)),
    )
    let init_code = ensure_stack_capacity(cenv, init_code)
    (cenv, init_code, env.fun_code)
  }
  let fv = cenv.in_env.val.fv_rev.rev_map(fv => {
    match fv {
      FV(fv) => fv
      FUniv => abort("Vmbytegen.compile: universe free variable")
    }
  })
  dump_bytecodes(init_code, fun_code, fv)
  let res = init_code.concat(fun_code)
  let (code, patch) = to_memory(fv.to_array(), res)
  (mask, code, patch)
}

///|
/// Vmbytegen.warn_compile_error
let warn_compile_error : @lib.WarnMsg[VmError] = @lib.CWarnings::create(
  name="bytecode-compiler-failed-compilation",
  category=@lib.CoreCategories::bytecode_compiler(),
  vm_pr_error,
)

///|
/// The second Vmbytegen.compile: [None] when the VM is disabled or, when
/// not [fail_on_error], when the compilation fails.
fn vm_compile_checked(
  share~ : Bool,
  fail_on_error~ : Bool,
  uinstance~ : VmUInstance,
  env : Env,
  sigma : GenlambdaEvars,
  c : Constr,
) -> (Array[Bool], ToPatch, Patches)? raise {
  if !env.typing_flags().enable_VM {
    return None
  }
  Some(vm_compile_main(share~, uinstance~, env, sigma, c)) catch {
    CompileError(msg) =>
      if fail_on_error {
        raise CompileError(msg)
      } else {
        warn_compile_error.warn(msg)
        None
      }
    e => raise e
  }
}

///|
/// Vmbytegen.compile_constant_body: the VM code of a constant body. [sigma]
/// gives the private constants of a proof, which are not in [env] (see
/// vmlibrary.mbt).
pub fn compile_constant_body(
  fail_on_error~ : Bool,
  sigma? : GenlambdaEvars,
  env : Env,
  univs : Universes,
  body : ConstantDef,
) -> BodyCode raise {
  let sigma = match sigma {
    Some(sigma) => sigma
    None => empty_evars(env)
  }
  match body {
    Undef(_) | OpaqueDef(_) | Primitive(_) => BCconstant
    Symbol(_) => BCuncompiled
    Def(body) => {
      let instance_size = universes_context(univs).size()
      let alias_ = match body {
        Const(kn1, u) if is_univ_copy(instance_size, u) => {
          // we use the canonical name of the constant
          let con = KerPair::make1(kn1.canonical)
          let kn = vm_get_alias(env, sigma, con)
          let cb = lookup_constant_handler(env, sigma.evars_val, kn)
          match cb.const_body {
            Primitive(_) => None
            _ => Some(kn)
          }
        }
        _ => None
      }
      match alias_ {
        Some(kn) => BCalias(kn)
        None => {
          let uinstance = UInstBound(instance_size.0, instance_size.1)
          match
            vm_compile_checked(
              share=true,
              fail_on_error~,
              uinstance~,
              env,
              sigma,
              body,
            ) {
            None => BCuncompiled
            Some((mask, code, patch)) => BCdefined(mask, code, patch)
          }
        }
      }
    }
  }
}

///|
/// Vmbytegen.compile: the mask of the used arguments, the code and the
/// relocations of a closed term ([None] when the VM is disabled, or when
/// the compilation fails and not [fail_on_error]).
pub fn vm_compile(
  share~ : Bool,
  fail_on_error~ : Bool,
  env : Env,
  sigma : GenlambdaEvars,
  c : Constr,
) -> (Array[Bool], ToPatch, Patches)? raise {
  vm_compile_checked(
    share~,
    fail_on_error~,
    uinstance=UInstGlobal,
    env,
    sigma,
    c,
  )
}

///|
/// Vmbytegen.compile_alias: shortcut of [compile_constant_body] used during
/// module strengthening.
pub fn[A] compile_alias(kn : Constant) -> PBodyCode[A] {
  BCalias(KerPair::make1(kn.canonical))
}
