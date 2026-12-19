// Port of tactics/cbn.ml (weak-head and strong cbn reduction, with the
// refolding of constants).
//
// This file holds the delayed closures ([CbnClos]), the stack of unfolded
// constants ([Cst_stack]) and the machine stack ([Stack]); the reduction
// machine and the public functions [whd_cbn] / [norm_cbn] are in
// cbn_part2.mbt.
//
// Deviations:
// * [CbnClos.t] is the private struct [CbnClos] (its cache [forced] is a
//   mutable field); [CbnClos.subs] is [@kernel.Subs[CbnClos]] (alias
//   [CbnSubs]). The functions of the module are methods [CbnClos::...] or
//   [cbn_clos_*] functions. [EConstr.Vars.esubst] (not exported by the
//   MoonBit engine for arbitrary substituends) is the private [cbn_esubst].
// * [Cst_stack.t] is a list of records [CbnCstElt] instead of 4-tuples;
//   [cst_info] is [CbnCstInfo]; the functions are [cbn_cst_*].
// * [Stack.member] is [CbnMember] with constructors prefixed by [Cbn]
//   ([CbnApp], [CbnCase], [CbnProj], [CbnFix], [CbnPrimitive], [CbnCst]):
//   the package has other enums with constructors [App], [Case], ...
//   The record of [Cst] is [CbnCstFrame] (field [const] is [const_], a
//   reserved word); [cst_member] is [CbnCstMember] ([CbnCstConst],
//   [CbnCstProj]). [Stack.case_stk] is [@pretyping.CaseStk]. The functions
//   are [cbn_stack_*].
// * [Stack.tail]'s [Invalid_argument] and [Stack.nth]'s [Not_found] are
//   raised ([@clib.InvalidArgument], [@clib.NotFound]) and propagate out
//   of the machine as upstream. [Option.get] failures, the [CList.skipn]
//   failure (which cannot happen, see [cbn_stack_get_next_primitive_args])
//   and [assert false] abort.
// * Debug printers: [UVars.Instance.pr Sorts.raw_printer] is
//   [Instance::to_string]; [Constr.debug_print_fix] is ported privately
//   ([cbn_debug_print_fix]).

///|
/// [CbnClos.subs]
type CbnSubs = @kernel.Subs[CbnClos]

///|
/// [CbnClos.t]: a term under a delayed explicit substitution. [force] is
/// deliberately cached for non-identity substitutions: several
/// refolding/progress checks compare the same delayed closure repeatedly.
priv struct CbnClos {
  term : @kernel.Constr
  subst : CbnSubs
  mut forced : @kernel.Constr?
}

///|
/// [CbnClos.id_subst]
let cbn_id_subst : CbnSubs = @kernel.subs_id(0)

///|
/// [CbnClos.inject]
fn CbnClos::inject(term : @kernel.Constr) -> CbnClos {
  { term, subst: cbn_id_subst, forced: None, }
}

///|
/// [CbnClos.lift]
fn CbnClos::lift(n : Int32, c : CbnClos) -> CbnClos {
  if n == 0 {
    c
  } else {
    { term: c.term, subst: @kernel.subs_shft(n, c.subst), forced: None, }
  }
}

///|
/// [CbnClos.mk_clos]: important optim: expand rel eagerly.
fn cbn_mk_clos(subst : CbnSubs, term : @kernel.Constr) -> CbnClos {
  if @kernel.is_subs_id(subst) {
    CbnClos::inject(term)
  } else {
    match term {
      Rel(n) =>
        match @kernel.expand_rel(n, subst) {
          Ok((k, v)) => CbnClos::lift(k, v)
          Err((k, _)) => CbnClos::inject(@engine.mk_rel(k))
        }
      _ => { term, subst, forced: None, }
    }
  }
}

///|
/// [CbnClos.mk_clos_vect]
fn cbn_mk_clos_vect(
  subst : CbnSubs,
  v : Array[@kernel.Constr],
) -> Array[CbnClos] {
  v.map(t => cbn_mk_clos(subst, t))
}

///|
/// [CbnClos.is_id_subst]
fn CbnClos::is_id_subst(c : CbnClos) -> Bool {
  @kernel.is_subs_id(c.subst)
}

///|
/// [CbnClos.mk_app]: closure-level application used by internal
/// continuations that need to keep constructor/constant spines without
/// forcing all arguments.
fn CbnClos::mk_app(f : CbnClos, args : @list.List[CbnClos]) -> CbnClos {
  match args {
    Empty => f
    More(_) => {
      let nargs = args.length()
      let term = @engine.mk_app_e(
        @engine.mk_rel(1),
        Array::makei(nargs, i => @engine.mk_rel(i + 2)),
      )
      // List.fold_right Esubst.subs_cons (f :: args) id_subst
      let arr = args.to_array()
      let mut subst = cbn_id_subst
      for k = arr.length() - 1; k >= 0; k = k - 1 {
        subst = @kernel.subs_cons(arr[k], subst)
      }
      subst = @kernel.subs_cons(f, subst)
      cbn_mk_clos(subst, term)
    }
  }
}

///|
/// [CbnClos.mk_array]
fn CbnClos::mk_array(
  u : @kernel.Instance,
  elems : Array[CbnClos],
  def : CbnClos,
  ty : CbnClos,
) -> CbnClos {
  let n = elems.length()
  let term : @kernel.Constr = Array(
    u,
    Array::makei(n, i => @engine.mk_rel(i + 1)),
    @engine.mk_rel(n + 1),
    @engine.mk_rel(n + 2),
  )
  // List.fold_right Esubst.subs_cons (Array.to_list elems @ [def; ty]) id_subst
  let mut subst = @kernel.subs_cons(ty, cbn_id_subst)
  subst = @kernel.subs_cons(def, subst)
  for k = n - 1; k >= 0; k = k - 1 {
    subst = @kernel.subs_cons(elems[k], subst)
  }
  cbn_mk_clos(subst, term)
}

///|
/// [CbnClos.force]
fn CbnClos::force(c : CbnClos) -> @kernel.Constr {
  if @kernel.is_subs_id(c.subst) {
    c.term
  } else {
    match c.forced {
      Some(t) => t
      None => {
        let t = cbn_force_constr(c.subst, c.term)
        c.forced = Some(t)
        t
      }
    }
  }
}

///|
/// [EConstr.Vars.esubst (fun k v -> force (lift k v))]
fn cbn_esubst(subst : CbnSubs, c : @kernel.Constr) -> @kernel.Constr {
  fn go(subst : CbnSubs, c : @kernel.Constr) -> @kernel.Constr {
    match c {
      Rel(i) =>
        match @kernel.expand_rel(i, subst) {
          Ok((k, v)) => CbnClos::lift(k, v).force()
          Err((m, _)) => @engine.mk_rel(m)
        }
      // (not in upstream: deep applications by a loop)
      App(_) => @kernel.map_app_spine(c, c => go(subst, c))
      _ => @kernel.map_with_binders(s => @kernel.subs_lift(s), go, subst, c)
    }
  }

  if @kernel.is_subs_id(subst) {
    c
  } else {
    go(subst, c)
  }
}

///|
/// [CbnClos.force_constr]
fn cbn_force_constr(subs : CbnSubs, c : @kernel.Constr) -> @kernel.Constr {
  cbn_esubst(subs, c)
}

///|
/// [CbnClos.force_vect]
fn cbn_force_vect(v : Array[CbnClos]) -> Array[@kernel.Constr] {
  v.map(c => c.force())
}

///|
/// [CbnClos.force_invert]
fn cbn_force_invert(
  subs : CbnSubs,
  iv : @kernel.CaseInvert,
) -> @kernel.CaseInvert {
  match iv {
    NoInvert => NoInvert
    CaseInvert(indices) =>
      CaseInvert(indices.map(c => cbn_force_constr(subs, c)))
  }
}

///|
/// [CbnClos.force_return]
fn cbn_force_return(
  subs : CbnSubs,
  ret : @kernel.CaseReturn,
) -> @kernel.CaseReturn {
  {
    ..ret,
    body: cbn_force_constr(
      @kernel.subs_liftn(ret.names.length(), subs),
      ret.body,
    ),
  }
}

///|
/// [CbnClos.force_branches]
fn cbn_force_branches(
  subs : CbnSubs,
  brs : Array[@kernel.CaseBranch],
) -> Array[@kernel.CaseBranch] {
  brs.map(br => {
    names: br.names,
    body: cbn_force_constr(@kernel.subs_liftn(br.names.length(), subs), br.body),
  })
}

///|
/// [CbnClos.force_case]
fn cbn_force_case(
  subs : CbnSubs,
  cs : @pretyping.CaseStk,
) -> @pretyping.CaseStk {
  let pms = cs.pms.map(c => cbn_force_constr(subs, c))
  let ret = cbn_force_return(subs, cs.ret)
  let iv = cbn_force_invert(subs, cs.iv)
  let brs = cbn_force_branches(subs, cs.brs)
  @pretyping.mk_case_stk(cs.ci, cs.u, pms, ret, iv, brs)
}

///|
/// [CbnClos.mk_clos_fix]: the fixpoint with closures for its types and
/// bodies.
fn cbn_mk_clos_fix(
  subs : CbnSubs,
  f : @kernel.Fixpoint,
) -> (
  Array[Int32],
  Int32,
  Array[@kernel.BinderAnnot],
  Array[CbnClos],
  Array[CbnClos],
) {
  let nas = f.decl.names
  (
    f.recindxs,
    f.index,
    nas,
    cbn_mk_clos_vect(subs, f.decl.types),
    cbn_mk_clos_vect(@kernel.subs_liftn(nas.length(), subs), f.decl.bodies),
  )
}

///|
/// [CbnClos.force_fix]
fn cbn_force_fix(subs : CbnSubs, f : @kernel.Fixpoint) -> @kernel.Fixpoint {
  let (ri, n, names, types, bodies) = cbn_mk_clos_fix(subs, f)
  {
    recindxs: ri,
    index: n,
    decl: {
      names,
      types: cbn_force_vect(types),
      bodies: cbn_force_vect(bodies),
    },
  }
}

///|
/// [CbnClos.force_cofix]
fn cbn_force_cofix(
  subs : CbnSubs,
  cf : @kernel.CoFixpoint,
) -> @kernel.CoFixpoint {
  let nb = cf.decl.bodies.length()
  {
    index: cf.index,
    decl: {
      names: cf.decl.names,
      types: cbn_force_vect(cbn_mk_clos_vect(subs, cf.decl.types)),
      bodies: cbn_force_vect(
        cbn_mk_clos_vect(@kernel.subs_liftn(nb, subs), cf.decl.bodies),
      ),
    },
  }
}

///|
/// [CbnClos.equal]
fn CbnClos::equal(sigma : @engine.EvarMap, a : CbnClos, b : CbnClos) -> Bool {
  (physical_equal(a.term, b.term) && physical_equal(a.subst, b.subst)) ||
  ({
    let a = a.force()
    let b = b.force()
    @engine.eq_constr_e(sigma, a, b)
  })
}

///|
/// [CbnClos.kind]: the head of the closure, with the substitution its
/// immediate subterms live in.
fn CbnClos::kind(
  sigma : @engine.EvarMap,
  c : CbnClos,
) -> (CbnSubs, @kernel.Constr) {
  let mut c = c
  while true {
    let k = @engine.kind(sigma, c.term)
    match k {
      Rel(n) =>
        match @kernel.expand_rel(n, c.subst) {
          Ok((k2, v)) => c = CbnClos::lift(k2, v)
          // subst is ignored here
          Err((k2, _)) => return (cbn_id_subst, @engine.mk_rel(k2))
        }
      _ => return (c.subst, k)
    }
  }
  abort("unreachable")
}

///|
/// [CbnClos.array_view]
priv struct CbnArrayView {
  array_length : Int32
  array_get : (Int32) -> CbnClos
  array_default : CbnClos
}

///|
/// [CbnClos.array_view]
fn CbnClos::array_view(sigma : @engine.EvarMap, c : CbnClos) -> CbnArrayView? {
  match CbnClos::kind(sigma, c) {
    (subs, Array(_, elems, def, _)) =>
      Some({
        array_length: elems.length(),
        array_get: i => cbn_mk_clos(subs, elems[i]),
        array_default: cbn_mk_clos(subs, def),
      })
    _ => None
  }
}

// Cst_stack: the stack of unfolded constants ---------------------------------

///|
/// [cst_info]
priv struct CbnCstInfo {
  volatile_ : Bool
  refold_after_iota : Bool
}

///|
/// An element [(constant, params, args, info)] of [Cst_stack.t]:
/// - constant applied to params = term in head applied to args
/// - there is at most one element with an empty list of args, it must be
///   the first.
/// - in args, the int represents the index of the first arg to consider
priv struct CbnCstElt {
  cst : @kernel.Constr
  params : @list.List[CbnClos]
  args : @list.List[(Int32, Array[CbnClos])]
  info : CbnCstInfo
}

///|
/// [Cst_stack.t]
type CbnCstStack = @list.List[CbnCstElt]

///|
/// [Cst_stack.empty]
fn cbn_cst_empty() -> CbnCstStack {
  @list.List([])
}

///|
/// [Cst_stack.all_volatile]
fn cbn_cst_all_volatile(l : CbnCstStack) -> Bool {
  l.all(e => e.info.volatile_)
}

///|
/// [Cst_stack.drop_useless]
fn cbn_cst_drop_useless(l : CbnCstStack) -> CbnCstStack {
  match l {
    More(_, tail=More({ args: Empty, .. }, tail=_) as q) => q
    l => l
  }
}

///|
/// [Cst_stack.add_param]
fn cbn_cst_add_param(h : CbnClos, cst_l : CbnCstStack) -> CbnCstStack {
  let append2cst = (e : CbnCstElt) => {
    match e.args {
      Empty => { ..e, params: e.params.prepend(h), }
      More((i, t), tail=q) =>
        if i == t.length() - 1 {
          { ..e, args: q, }
        } else {
          { ..e, args: q.prepend((i + 1, t)), }
        }
    }
  }
  cbn_cst_drop_useless(cst_l.map(append2cst))
}

///|
/// [Cst_stack.add_args]
fn cbn_cst_add_args(cl : Array[CbnClos], l : CbnCstStack) -> CbnCstStack {
  l.map(e => { ..e, args: e.args.prepend((0, cl)), })
}

///|
/// [Cst_stack.add_cst ?volatile_ ?refold_after_iota cst l]
fn cbn_cst_add_cst(
  volatile_~ : Bool = false,
  refold_after_iota~ : Bool = false,
  cst : @kernel.Constr,
  l : CbnCstStack,
) -> CbnCstStack {
  match l {
    More({ args: Empty, .. }, tail=_) => l
    l =>
      l.prepend({
        cst,
        params: @list.List([]),
        args: @list.List([]),
        info: { volatile_, refold_after_iota, },
      })
  }
}

///|
/// [Cst_stack.best_cst]
fn cbn_cst_best_cst(l : CbnCstStack) -> (@kernel.Constr, @list.List[CbnClos])? {
  match l {
    More({ cst, params, args: Empty, .. }, tail=_) => Some((cst, params))
    _ => None
  }
}

///|
/// [Cst_stack.reference]
fn cbn_cst_reference(
  sigma : @engine.EvarMap,
  t : CbnCstStack,
) -> (@kernel.Constant, @list.List[@kernel.Constr])? {
  match cbn_cst_best_cst(t) {
    Some((c, params)) =>
      // isConst sigma c, destConst sigma c
      match @engine.kind(sigma, c) {
        Const(kn, _) => Some((kn, params.map(p => p.force())))
        _ => None
      }
    None => None
  }
}

///|
/// [Cst_stack.best_replace sigma d cst_l c]: makes the best replacement
/// for [d] by [cst_l] in [c].
fn cbn_cst_best_replace(
  sigma : @engine.EvarMap,
  d : @kernel.Constr,
  cst_l : CbnCstStack,
  c : @kernel.Constr,
) -> @kernel.Constr {
  let reconstruct_head = (
    t : @kernel.Constr,
    args : @list.List[(Int32, Array[CbnClos])],
  ) => {
    args.fold(init=t, (t, ia) => {
      let (i, args) = ia
      let args = cbn_force_vect(args[i:].to_owned())
      @engine.mk_app_e(t, args)
    })
  }
  // List.fold_right
  cst_l
  .rev()
  .fold(init=c, (t, e) => {
    @engine.replace_term(
      sigma,
      reconstruct_head(d, e.args),
      @engine.applist(e.cst, e.params.rev_map(p => p.force())),
      t,
    )
  })
}

///|
/// [Cst_stack.pr env sigma pr_a l]
fn cbn_cst_pr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pr_a : (CbnClos) -> @lib.Pp,
  l : CbnCstStack,
) -> @lib.Pp {
  let p_c = c => @engine.Internal::print_constr_env(env, sigma, c)
  @lib.prlist_with_sep(
    @lib.pr_semicolon,
    (e : CbnCstElt) => {
      @lib.hov(
        1,
        @lib.str("(") +
        p_c(e.cst) +
        @lib.str(")") +
        @lib.spc() +
        @lib.pr_sequence(pr_a, e.params) +
        @lib.spc() +
        @lib.str("(args:") +
        @lib.pr_sequence(
          (ia : (Int32, Array[CbnClos])) => {
            @lib.prvect_with_sep(@lib.spc, pr_a, ia.1[ia.0:])
          },
          e.args,
        ) +
        @lib.str(")") +
        (if e.info.volatile_ { @lib.str(" (volatile)") } else { @lib.mt() }) +
        (if e.info.refold_after_iota {
          @lib.str(" (refold-after-iota)")
        } else {
          @lib.mt()
        }),
      )
    },
    l,
  )
}

// Stack: the machine stacks (= lambda-bar-calculus' contexts) ----------------

///|
/// [Stack.cst_member]
priv enum CbnCstMember {
  CbnCstConst(@kernel.Constant, @kernel.Instance)
  CbnCstProj(@kernel.Projection, @kernel.Relevance)
}

///|
/// The record of [Stack.Cst].
priv struct CbnCstFrame {
  const_ : CbnCstMember
  curr : Int32
  remains : @list.List[Int32]
  params : @list.List[CbnMember]
  volatile_ : Bool
  refold_after_iota : Bool
  cst_l : CbnCstStack
}

///|
/// [Stack.member]. [CbnApp(i, a, j)] is the app node of the arguments
/// [a[i..j]] (first relevant position, arguments, last relevant position;
/// invariant: [i <= j]; there is no array reallocation).
priv enum CbnMember {
  CbnApp(Int32, Array[CbnClos], Int32)
  CbnCase(CbnSubs, @pretyping.CaseStk, CbnCstStack)
  CbnProj(@kernel.Projection, @kernel.Relevance, CbnCstStack)
  CbnFix(CbnSubs, @kernel.Fixpoint, @list.List[CbnMember], CbnCstStack)
  CbnPrimitive(
    @kernel.CPrimitive,
    (@kernel.Constant, @kernel.Instance),
    @list.List[CbnMember],
    @list.List[@kernel.ArgKind],
    CbnCstStack,
  )
  CbnCst(CbnCstFrame)
}

///|
/// [Stack.t]
type CbnStack = @list.List[CbnMember]

///|
/// The machine states: [(term, stack)].
type CbnState = (CbnClos, CbnStack)

///|
/// [Constr.debug_print_fix]
fn cbn_debug_print_fix(
  pr_constr : (CbnClos) -> @lib.Pp,
  f : (
    Array[Int32],
    Int32,
    Array[@kernel.BinderAnnot],
    Array[CbnClos],
    Array[CbnClos],
  ),
) -> @lib.Pp {
  let (t, i, lna, tl, bl) = f
  let fixl = @list.List(
    Array::makei(lna.length(), k => (lna[k].name, t[k], tl[k], bl[k])),
  )
  @lib.hov(
    1,
    @lib.str("fix ") +
    @lib.int(i) +
    @lib.spc() +
    @lib.str("{") +
    @lib.v(
      0,
      @lib.prlist_with_sep(
        @lib.spc,
        (x : (@kernel.Name, Int32, CbnClos, CbnClos)) => {
          let (na, i, ty, bd) = x
          @lib.str(na.to_string()) +
          @lib.str("/") +
          @lib.int(i) +
          @lib.str(":") +
          pr_constr(ty) +
          @lib.cut() +
          @lib.str(":=") +
          pr_constr(bd)
        },
        fixl,
      ),
    ) +
    @lib.str("}"),
  )
}

///|
/// [Projection.debug_print]
fn cbn_projection_debug_print(p : @kernel.Projection) -> @lib.Pp {
  let r = p.repr
  let s = r.ind.mind.to_string() +
    "." +
    r.ind.idx.to_string() +
    ".(" +
    r.arg.to_string() +
    ")"
  @lib.str(if p.unfolded { "unfolded(" + s + ")" } else { s })
}

///|
/// [Stack.pr_app_node]
fn cbn_stack_pr_app_node(
  pr : (CbnClos) -> @lib.Pp,
  i : Int32,
  a : Array[CbnClos],
  j : Int32,
) -> @lib.Pp {
  @lib.surround(@lib.prvect_with_sep(@lib.pr_comma, pr, a[i:j + 1]))
}

///|
/// [Stack.pr_member]
fn cbn_stack_pr_member(pr_c : (CbnClos) -> @lib.Pp, mem : CbnMember) -> @lib.Pp {
  let pr_c = x => @lib.hov(1, pr_c(x))
  match mem {
    CbnApp(i, a, j) => @lib.str("ZApp") + cbn_stack_pr_app_node(pr_c, i, a, j)
    CbnCase(subs, cs, _) =>
      @lib.str("ZCase(") +
      @lib.prvect_with_sep(
        @lib.pr_bar,
        (br : @kernel.CaseBranch) => {
          let b = cbn_mk_clos(
            @kernel.subs_liftn(br.names.length(), subs),
            br.body,
          )
          pr_c(b)
        },
        cs.brs,
      ) +
      @lib.str(")")
    CbnProj(p, _, _) =>
      @lib.str("ZProj(") + cbn_projection_debug_print(p) + @lib.str(")")
    CbnFix(subs, f, args, _) => {
      let f = cbn_mk_clos_fix(subs, f)
      @lib.str("ZFix(") +
      cbn_debug_print_fix(pr_c, f) +
      @lib.pr_comma() +
      cbn_stack_pr(pr_c, args) +
      @lib.str(")")
    }
    CbnPrimitive(p, _, args, _, _) =>
      @lib.str("ZPrimitive(") +
      @lib.str(p.to_string()) +
      @lib.pr_comma() +
      cbn_stack_pr(pr_c, args) +
      @lib.str(")")
    CbnCst(fr) =>
      @lib.str("ZCst(") +
      cbn_stack_pr_cst_member(fr.const_) +
      @lib.pr_comma() +
      @lib.int(fr.curr) +
      @lib.pr_comma() +
      @lib.prlist_with_sep(@lib.pr_semicolon, @lib.int, fr.remains) +
      @lib.pr_comma() +
      cbn_stack_pr(pr_c, fr.params) +
      (if fr.refold_after_iota {
        @lib.str(", refold-after-iota")
      } else {
        @lib.mt()
      }) +
      @lib.str(")")
  }
}

///|
/// [Stack.pr]
fn cbn_stack_pr(pr_c : (CbnClos) -> @lib.Pp, l : CbnStack) -> @lib.Pp {
  @lib.prlist_with_sep(
    @lib.pr_semicolon,
    x => @lib.hov(1, cbn_stack_pr_member(pr_c, x)),
    l,
  )
}

///|
/// [Stack.pr_cst_member]
fn cbn_stack_pr_cst_member(c : CbnCstMember) -> @lib.Pp {
  match c {
    CbnCstConst(c, u) =>
      if u.is_empty() {
        @lib.str(c.to_string())
      } else {
        @lib.str("(") +
        @lib.str(c.to_string()) +
        @lib.str(", ") +
        @lib.str(u.to_string()) +
        @lib.str(")")
      }
    CbnCstProj(p, _) =>
      @lib.str(".(") + cbn_projection_debug_print(p) + @lib.str(")")
  }
}

///|
/// [Stack.empty]
fn cbn_stack_empty() -> CbnStack {
  @list.List([])
}

///|
/// [Stack.append_app]
fn cbn_stack_append_app(v : Array[CbnClos], s : CbnStack) -> CbnStack {
  let le = v.length()
  if le == 0 {
    s
  } else {
    s.prepend(CbnApp(0, v, le - 1))
  }
}

///|
/// [Stack.decomp_node]
fn cbn_stack_decomp_node(
  i : Int32,
  l : Array[CbnClos],
  j : Int32,
  sk : CbnStack,
) -> (CbnClos, CbnStack) {
  if i < j {
    (l[i], sk.prepend(CbnApp(i + 1, l, j)))
  } else {
    (l[i], sk)
  }
}

///|
/// [Stack.decomp]
fn cbn_stack_decomp(s : CbnStack) -> (CbnClos, CbnStack)? {
  match s {
    More(CbnApp(i, l, j), tail=s) => Some(cbn_stack_decomp_node(i, l, j, s))
    _ => None
  }
}

///|
/// [Stack.decomp_node_last]
fn cbn_stack_decomp_node_last(
  i : Int32,
  l : Array[CbnClos],
  j : Int32,
  sk : CbnStack,
) -> (CbnClos, CbnStack) {
  if i < j {
    (l[j], sk.prepend(CbnApp(i, l, j - 1)))
  } else {
    (l[j], sk)
  }
}

///|
/// [CArray.equal]
fn[A] cbn_array_equal(f : (A, A) -> Bool, a : Array[A], b : Array[A]) -> Bool {
  if physical_equal(a, b) {
    return true
  }
  let len = a.length()
  if len != b.length() {
    return false
  }
  for i in 0..<len {
    if !f(a[i], b[i]) {
      return false
    }
  }
  true
}

///|
/// [Stack.equal env sigma sk1 sk2]
fn cbn_stack_equal(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sk1 : CbnStack,
  sk2 : CbnStack,
) -> Bool {
  cbn_stack_equal_rec(env, sigma, sk1.rev(), sk2.rev())
}

///|
fn cbn_stack_equal_cst_member(x : CbnCstMember, y : CbnCstMember) -> Bool {
  match (x, y) {
    (CbnCstConst(c1, u1), CbnCstConst(c2, u2)) => c1 == c2 && u1 == u2
    (CbnCstProj(p1, _), CbnCstProj(p2, _)) => p1.repr == p2.repr
    _ => false
  }
}

///|
fn cbn_stack_eq_case(
  sigma : @engine.EvarMap,
  c1 : @pretyping.CaseStk,
  c2 : @pretyping.CaseStk,
) -> Bool {
  let eq_under_ctx = (
    nas1 : Array[@kernel.BinderAnnot],
    b1 : @kernel.Constr,
    nas2 : Array[@kernel.BinderAnnot],
    b2 : @kernel.Constr,
  ) => nas1.length() == nas2.length() && @engine.eq_constr_e(sigma, b1, b2)
  cbn_array_equal((a, b) => @engine.eq_constr_e(sigma, a, b), c1.pms, c2.pms) &&
  eq_under_ctx(c1.ret.names, c1.ret.body, c2.ret.names, c2.ret.body) &&
  cbn_array_equal(
    (a : @kernel.CaseBranch, b : @kernel.CaseBranch) => {
      eq_under_ctx(a.names, a.body, b.names, b.body)
    },
    c1.brs,
    c2.brs,
  )
}

///|
fn cbn_stack_equal_rec(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sk1 : CbnStack,
  sk2 : CbnStack,
) -> Bool {
  match (sk1, sk2) {
    (Empty, Empty) => true
    (More(CbnApp(i1, a1, j1), tail=s1), More(CbnApp(i2, a2, j2), tail=s2)) => {
      let (t1, s1b) = cbn_stack_decomp_node_last(i1, a1, j1, s1)
      let (t2, s2b) = cbn_stack_decomp_node_last(i2, a2, j2, s2)
      CbnClos::equal(sigma, t1, t2) && cbn_stack_equal_rec(env, sigma, s1b, s2b)
    }
    (More(CbnCase(subs1, c1, _), tail=s1), More(CbnCase(subs2, c2, _), tail=s2)) => {
      let c1 = cbn_force_case(subs1, c1)
      let c2 = cbn_force_case(subs2, c2)
      cbn_stack_eq_case(sigma, c1, c2) &&
      cbn_stack_equal_rec(env, sigma, s1, s2)
    }
    (More(CbnProj(p, _, _), tail=s1), More(CbnProj(p2, _, _), tail=s2)) =>
      p.repr == p2.repr && cbn_stack_equal_rec(env, sigma, s1, s2)
    (
      More(CbnFix(subs1, f1, st1, _), tail=s1),
      More(CbnFix(subs2, f2, st2, _), tail=s2),
    ) => {
      let f1 = cbn_force_fix(subs1, f1)
      let f2 = cbn_force_fix(subs2, f2)
      @engine.eq_constr_e(sigma, @engine.mk_fix(f1), @engine.mk_fix(f2)) &&
      cbn_stack_equal_rec(env, sigma, st1.rev(), st2.rev()) &&
      cbn_stack_equal_rec(env, sigma, s1, s2)
    }
    (More(CbnCst(c1), tail=s1), More(CbnCst(c2), tail=s2)) =>
      cbn_stack_equal_cst_member(c1.const_, c2.const_) &&
      cbn_stack_equal_rec(env, sigma, c1.params.rev(), c2.params.rev()) &&
      cbn_stack_equal_rec(env, sigma, s1, s2)
    _ => false
  }
}

///|
/// [Stack.append_app_list]
fn cbn_stack_append_app_list(l : @list.List[CbnClos], s : CbnStack) -> CbnStack {
  cbn_stack_append_app(l.to_array(), s)
}

///|
/// [Stack.args_size]
fn cbn_stack_args_size(s : CbnStack) -> Int32 {
  let mut n = 0
  let mut s = s
  while s is More(CbnApp(i, _, j), tail=rest) {
    n = n + j + 1 - i
    s = rest
  }
  n
}

///|
/// [Stack.strip_app]
fn cbn_stack_strip_app(s : CbnStack) -> (CbnStack, CbnStack) {
  let out = []
  let mut s = s
  while s is More(CbnApp(_) as e, tail=rest) {
    out.push(e)
    s = rest
  }
  (@list.List(out), s)
}

///|
/// [Stack.strip_n_app n s]
fn cbn_stack_strip_n_app(
  n : Int32,
  s : CbnStack,
) -> (CbnStack, CbnClos, CbnStack)? {
  let out = []
  let mut n = n
  let mut s = s
  while true {
    match s {
      More(CbnApp(i, a, j) as e, tail=rest) => {
        let nb = j - i + 1
        if n >= nb {
          n = n - nb
          out.push(e)
          s = rest
        } else {
          let p = i + n
          if n != 0 {
            out.push(CbnApp(i, a, p - 1))
          }
          let after = if j > p {
            rest.prepend(CbnApp(p + 1, a, j))
          } else {
            rest
          }
          return Some((@list.List(out), a[p], after))
        }
      }
      _ => return None
    }
  }
  None
}

///|
/// [Stack.will_expose_iota]
fn cbn_stack_will_expose_iota(args : CbnStack) -> Bool {
  args.any(m => {
    match m {
      CbnFix(_, _, _, l) | CbnCase(_, _, l) | CbnProj(_, _, l) =>
        cbn_cst_all_volatile(l)
      CbnCst(fr) => cbn_cst_all_volatile(fr.cst_l)
      CbnApp(_) | CbnPrimitive(_) => false
    }
  })
}

///|
/// [Stack.list_of_app_stack]
fn cbn_stack_list_of_app_stack(s : CbnStack) -> @list.List[CbnClos]? {
  let out = []
  let mut s = s
  while s is More(CbnApp(i, a, j), tail=rest) {
    for k in i..<=j {
      out.push(a[k])
    }
    s = rest
  }
  match s {
    Empty => Some(@list.List(out))
    _ => None
  }
}

///|
/// [Stack.app_stack_for_all]
fn cbn_stack_app_stack_for_all(p : (CbnClos) -> Bool, s : CbnStack) -> Bool {
  let mut s = s
  while true {
    match s {
      More(CbnApp(i, a, j), tail=rest) => {
        for k in i..<=j {
          if !p(a[k]) {
            return false
          }
        }
        s = rest
      }
      Empty => return true
      More(_) => return false
    }
  }
  false
}

///|
/// [Stack.tail n s]
fn cbn_stack_tail(n0 : Int32, s0 : CbnStack) -> CbnStack raise {
  let mut n = n0
  let mut s = s0
  while n != 0 {
    match s {
      More(CbnApp(i, a, j), tail=rest) => {
        let nb = j - i + 1
        if n >= nb {
          n = n - nb
          s = rest
        } else {
          let p = i + n
          return if j >= p { rest.prepend(CbnApp(p, a, j)) } else { rest }
        }
      }
      _ => raise @clib.InvalidArgument("Reductionops.Stack.tail")
    }
  }
  s
}

///|
/// [Stack.nth s p]
fn cbn_stack_nth(s : CbnStack, p : Int32) -> CbnClos raise {
  match cbn_stack_strip_n_app(p, s) {
    Some((_, el, _)) => el
    None => raise @clib.NotFound
  }
}

///|
/// [Stack.best_state_opt sigma sk l] (breaks the abstraction of
/// Cst_stack).
fn cbn_stack_best_state_opt(
  sigma : @engine.EvarMap,
  sk : CbnStack,
  l : CbnCstStack,
) -> CbnState? {
  fn aux(
    sigma : @engine.EvarMap,
    sk : CbnStack,
    def : CbnState?,
    e : CbnCstElt,
  ) -> CbnState? {
    if e.info.volatile_ {
      return def
    }
    match e.args {
      Empty =>
        Some(
          (
            CbnClos::inject(e.cst),
            cbn_stack_append_app_list(e.params.rev(), sk),
          ),
        )
      More((i, t), tail=q) =>
        match cbn_stack_decomp(sk) {
          Some((el, sk2)) if CbnClos::equal(sigma, el, t[i]) =>
            if i == t.length() - 1 {
              aux(sigma, sk2, def, { ..e, args: q, })
            } else {
              aux(sigma, sk2, def, { ..e, args: q.prepend((i + 1, t)), })
            }
          _ => def
        }
    }
  }

  l.fold(init=None, (def, e) => aux(sigma, sk, def, e))
}

///|
/// [Stack.best_state]
fn cbn_stack_best_state(
  sigma : @engine.EvarMap,
  s : CbnState,
  l : CbnCstStack,
) -> CbnState {
  match cbn_stack_best_state_opt(sigma, s.1, l) {
    Some(s) => s
    None => s
  }
}

///|
/// [Stack.constr_of_cst_member]
fn cbn_stack_constr_of_cst_member(f : CbnCstMember, sk : CbnStack) -> CbnState {
  match f {
    CbnCstConst(c, u) => (CbnClos::inject(@engine.mk_const_u(c, u)), sk)
    CbnCstProj(p, r) =>
      match cbn_stack_decomp(sk) {
        Some((hd, sk)) =>
          (CbnClos::inject(@engine.mk_proj(p, r, hd.force())), sk)
        None => abort("assert false: Cbn.Stack.constr_of_cst_member")
      }
  }
}

///|
/// [Stack.zip ?refold sigma s]
fn cbn_stack_zip(
  refold~ : Bool = false,
  sigma : @engine.EvarMap,
  s : CbnState,
) -> @kernel.Constr {
  // [best_state_opt] only inspects the residual stack. Try it before
  // materializing eliminated terms: on success the reconstructed
  // case/fix/proj would be discarded immediately.
  let best_refold = (sk : CbnStack, l : CbnCstStack) => {
    cbn_stack_best_state_opt(sigma, sk, l)
  }
  let mut f = s.0
  let mut st = s.1
  while true {
    match st {
      Empty => return f.force()
      More(CbnApp(i, a, j), tail=rest) => {
        let a2 = if i == 0 && j == a.length() - 1 {
          a
        } else {
          a[i:j + 1].to_owned()
        }
        let args = cbn_force_vect(a2)
        f = CbnClos::inject(@engine.mk_app_e(f.force(), args))
        st = rest
      }
      More(CbnCase(subs, case, cst_l), tail=rest) =>
        match (if refold { best_refold(rest, cst_l) } else { None }) {
          Some((f2, s2)) => {
            f = f2
            st = s2
          }
          None => {
            let cs = cbn_force_case(subs, case)
            f = CbnClos::inject(
              Case(cs.ci, cs.u, cs.pms, cs.ret, cs.iv, f.force(), cs.brs),
            )
            st = rest
          }
        }
      More(CbnFix(subs, fix, st1, cst_l), tail=rest) => {
        let sk = st1.concat(cbn_stack_append_app([f], rest))
        match (if refold { best_refold(sk, cst_l) } else { None }) {
          Some((f2, s2)) => {
            f = f2
            st = s2
          }
          None => {
            f = CbnClos::inject(@engine.mk_fix(cbn_force_fix(subs, fix)))
            st = sk
          }
        }
      }
      More(CbnCst(fr), tail=rest) =>
        if refold {
          let sk = fr.params.concat(cbn_stack_append_app([f], rest))
          match fr.const_ {
            CbnCstConst(c, u) =>
              match best_refold(sk, fr.cst_l) {
                Some((f2, s2)) => {
                  f = f2
                  st = s2
                }
                None => {
                  f = CbnClos::inject(@engine.mk_const_u(c, u))
                  st = sk
                }
              }
            CbnCstProj(p, r) =>
              match cbn_stack_decomp(sk) {
                Some((hd, sk)) =>
                  match best_refold(sk, fr.cst_l) {
                    Some((f2, s2)) => {
                      f = f2
                      st = s2
                    }
                    None => {
                      f = CbnClos::inject(@engine.mk_proj(p, r, hd.force()))
                      st = sk
                    }
                  }
                None => abort("assert false: Cbn.Stack.zip")
              }
          }
        } else {
          let (f2, s2) = cbn_stack_constr_of_cst_member(
            fr.const_,
            fr.params.concat(cbn_stack_append_app([f], rest)),
          )
          f = f2
          st = s2
        }
      More(CbnProj(p, r, cst_l), tail=rest) =>
        match (if refold { best_refold(rest, cst_l) } else { None }) {
          Some((f2, s2)) => {
            f = f2
            st = s2
          }
          None => {
            f = CbnClos::inject(@engine.mk_proj(p, r, f.force()))
            st = rest
          }
        }
      More(CbnPrimitive(_, c, args, _, _), tail=rest) => {
        let sk = args.concat(cbn_stack_append_app([f], rest))
        f = CbnClos::inject(@engine.mk_const_u(c.0, c.1))
        st = sk
      }
    }
  }
  abort("unreachable")
}

///|
/// [Stack.check_native_args op stk]: is there enough arguments on [stk]
/// w.r.t. the arity of [op]?
fn cbn_stack_check_native_args(op : @kernel.CPrimitive, stk : CbnStack) -> Bool {
  let nargs = op.arity()
  let rargs = cbn_stack_args_size(stk)
  nargs <= rargs
}

///|
/// [Stack.get_next_primitive_args kargs stk]
fn cbn_stack_get_next_primitive_args(
  kargs : @list.List[@kernel.ArgKind],
  stk : CbnStack,
) -> (@list.List[@kernel.ArgKind], (CbnStack, CbnClos, CbnStack)?) {
  let mut n = 0
  let mut k = kargs
  while k is More(kd, tail=rest) && !(kd is Kwhnf) {
    n = n + 1
    k = rest
  }
  // List.skipn (n+1) kargs ([Failure] is never caught)
  guard n + 1 <= kargs.length() else {
    abort("Failure: List.skipn (Cbn.Stack.get_next_primitive_args)")
  }
  (kargs.drop(n + 1), cbn_stack_strip_n_app(n, stk))
}
