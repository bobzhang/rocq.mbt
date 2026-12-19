// Port of plugins/extraction/modutil.ml (+ modutil.mli): functions upon ML
// modules (iterations, searches, signatures, lookup of a declaration)
// and the optimisation of an ML structure ([optimize_struct]).
//
// Deviations:
// - [se_iter] / [struct_iter] are error-polymorphic in their three
//   callbacks; the exported iterations over references take non-raising
//   [do_ref]s ([DoRef]), as their upstream callers do.
// - [exception Found] is the file-private suberror [ModuFound];
//   [exception RemainingImplicit] is the file-private suberror
//   [ModuRemainingImplicit] (it is raised by the search function of
//   [check_for_remaining_implicits], which [struct_ast_search] calls, so
//   the private search [modu_struct_ast_search] is error-polymorphic in
//   it; the exported [struct_ast_search] takes a non-raising predicate).
// - [get_decl_in_structure]'s [Not_found] (from [search_structure] and
//   [List.assoc_f]) is an option; the anomaly it becomes aborts, as do
//   [assert false] and [List.sep_last] on an empty list (a [with]
//   declaration always has a non-empty path).
// - [needed] ([ModPath.Set.t], [Refset'.t]) uses sorted sets; only
//   membership is observable.

///|
/// [msid_of_mt]. Note: a syntax like [(F M) with ...] is actually legal,
/// see for instance bug #4720. Hence the code below tries to handle
/// [MTsig], maybe not in a perfect way, but that should be enough for the
/// use of [se_iter] below.
pub fn msid_of_mt(mt : MlModuleType) -> @kernel.ModPath {
  match mt {
    MTident(mp) => mp
    MTsig(mp, _) => mp
    MTwith(mt, _) => msid_of_mt(mt)
    MTfunsig(_) => abort("msid_of_mt: assert false") // A functor cannot be inside a MTwith
  }
}

///|
/// [List.sep_last l]
fn[A] modu_list_sep_last(l : @list.List[A]) -> (A, @list.List[A]) {
  match l {
    Empty => abort("List.sep_last")
    More(hd, tail=Empty) => (hd, @list.List([]))
    More(hd, tail=tl) => {
      let (l, tl) = modu_list_sep_last(tl)
      (l, tl.prepend(hd))
    }
  }
}

///|
/// [mt_iter] of [se_iter].
fn modu_mt_iter(
  do_spec : (MlSpec) -> Unit raise?,
  do_mp : (@kernel.ModPath) -> Unit raise?,
  mt : MlModuleType,
) -> Unit raise? {
  match mt {
    MTident(mp) => do_mp(mp)
    MTfunsig(_, mt, mt_) => {
      modu_mt_iter(do_spec, do_mp, mt)
      modu_mt_iter(do_spec, do_mp, mt_)
    }
    MTwith(mt, ML_With_type(rlv, idl, l, t)) => {
      let mp_mt = msid_of_mt(mt)
      let (l_, idl_) = modu_list_sep_last(idl)
      let mp_w = idl_.fold(init=mp_mt, (mp, l) => MPdot(mp, l))
      let r = @kernel.GlobRef::ConstRef(@kernel.KerPair::make2(mp_w, l_))
      let r = { glob: r, inst: rlv, }
      modu_mt_iter(do_spec, do_mp, mt)
      do_spec(Stype(r, l, Some(t)))
    }
    MTwith(mt, ML_With_module(idl, mp)) => {
      let mp_mt = msid_of_mt(mt)
      let mp_w = idl.fold(init=mp_mt, (mp, l) => MPdot(mp, l))
      modu_mt_iter(do_spec, do_mp, mt)
      do_mp(mp_w)
      do_mp(mp)
    }
    MTsig(_, sign) => sign.each(s => modu_spec_iter(do_spec, do_mp, s))
  }
}

///|
/// [spec_iter] of [se_iter].
fn modu_spec_iter(
  do_spec : (MlSpec) -> Unit raise?,
  do_mp : (@kernel.ModPath) -> Unit raise?,
  s : (String, MlSpecif),
) -> Unit raise? {
  match s.1 {
    Spec(s) => do_spec(s)
    Smodule(mt) => modu_mt_iter(do_spec, do_mp, mt)
    Smodtype(mt) => modu_mt_iter(do_spec, do_mp, mt)
  }
}

///|
/// [se_iter do_decl do_spec do_mp]: apply some functions upon all
/// [ml_decl] and [ml_spec] found in a [ml_structure].
fn se_iter(
  do_decl : (MlDecl) -> Unit raise?,
  do_spec : (MlSpec) -> Unit raise?,
  do_mp : (@kernel.ModPath) -> Unit raise?,
  se : (String, MlStructureElem),
) -> Unit raise? {
  match se.1 {
    SEdecl(d) => do_decl(d)
    SEmodule(m) => {
      modu_me_iter(do_decl, do_spec, do_mp, m.ml_mod_expr)
      modu_mt_iter(do_spec, do_mp, m.ml_mod_type)
    }
    SEmodtype(m) => modu_mt_iter(do_spec, do_mp, m)
  }
}

///|
/// [me_iter] of [se_iter].
fn modu_me_iter(
  do_decl : (MlDecl) -> Unit raise?,
  do_spec : (MlSpec) -> Unit raise?,
  do_mp : (@kernel.ModPath) -> Unit raise?,
  me : MlModuleExpr,
) -> Unit raise? {
  match me {
    MEident(mp) => do_mp(mp)
    MEfunctor(_, mt, me) => {
      modu_me_iter(do_decl, do_spec, do_mp, me)
      modu_mt_iter(do_spec, do_mp, mt)
    }
    MEapply(me, me_) => {
      modu_me_iter(do_decl, do_spec, do_mp, me)
      modu_me_iter(do_decl, do_spec, do_mp, me_)
    }
    MEstruct(_, sel) => sel.each(se => se_iter(do_decl, do_spec, do_mp, se))
  }
}

///|
/// [struct_iter do_decl do_spec do_mp s]
fn struct_iter(
  do_decl : (MlDecl) -> Unit raise?,
  do_spec : (MlSpec) -> Unit raise?,
  do_mp : (@kernel.ModPath) -> Unit raise?,
  s : MlStructure,
) -> Unit raise? {
  s.each(x => x.1.each(se => se_iter(do_decl, do_spec, do_mp, se)))
}

// Apply some fonctions upon all references in [ml_type], [ml_ast],
// [ml_decl], [ml_spec] and [ml_structure].

///|
/// [do_ref]
pub type DoRef = (Global) -> Unit

///|
/// [record_iter_references do_term kind]
fn record_iter_references(do_term : DoRef, k : InductiveKind) -> Unit {
  match k {
    Record(l) =>
      l.each(o => {
        match o {
          Some(r) => do_term(r)
          None => ()
        }
      })
    _ => ()
  }
}

///|
/// [type_iter_references do_type t]
pub fn type_iter_references(do_type : DoRef, t : MlType) -> Unit {
  fn iter(t : MlType) -> Unit {
    match t {
      Tglob(r, l) => {
        do_type(r)
        l.each(iter)
      }
      Tarr(a, b) => {
        iter(a)
        iter(b)
      }
      _ => ()
    }
  }

  iter(t)
}

///|
/// [patt_iter_references do_cons p]
fn patt_iter_references(do_cons : DoRef, p : MlPattern) -> Unit {
  fn iter(p : MlPattern) -> Unit {
    match p {
      Pcons(r, l) => {
        do_cons(r)
        l.each(iter)
      }
      Pusual(r) => do_cons(r)
      Ptuple(l) => l.each(iter)
      Prel(_) | Pwild => ()
    }
  }

  iter(p)
}

///|
/// [ast_iter_references do_term do_cons do_type a]
pub fn ast_iter_references(
  do_term : DoRef,
  do_cons : DoRef,
  do_type : DoRef,
  a : MlAst,
) -> Unit {
  fn iter(a : MlAst) -> Unit {
    ast_iter(iter, a)
    match a {
      MLglob(r) => do_term(r)
      MLcons(_, r, _) => do_cons(r)
      MLcase(ty, _, v) => {
        type_iter_references(do_type, ty)
        v.each(b => patt_iter_references(do_cons, b.1))
      }
      MLrel(_)
      | MLlam(_)
      | MLapp(_)
      | MLletin(_)
      | MLtuple(_)
      | MLfix(_)
      | MLexn(_)
      | MLdummy(_)
      | MLaxiom(_)
      | MLmagic(_)
      | MLuint(_)
      | MLfloat(_)
      | MLstring(_)
      | MLparray(_) => ()
    }
  }

  iter(a)
}

///|
/// [ind_iter_references do_term do_cons do_type ind]
fn ind_iter_references(
  do_term : DoRef,
  do_cons : DoRef,
  do_type : DoRef,
  ind : MlInd,
) -> Unit {
  let type_iter = (t : MlType) => type_iter_references(do_type, t)
  let cons_iter = (cp : Global, l : @list.List[MlType]) => {
    do_cons(cp)
    l.each(type_iter)
  }
  let packet_iter = (i : Int32, p : MlIndPacket) => {
    do_type(p.ip_typename_ref)
    if lang() is Ocaml {
      let inst = ind.ind_packets[0].ip_typename_ref.inst
      match ind.ind_equiv {
        Equiv(kne) =>
          do_type({
            glob: IndRef({ mind: @kernel.KerPair::make1(kne), idx: i, }),
            inst,
          })
        _ => ()
      }
    }
    p.ip_types.eachi((j, l) => cons_iter(p.ip_consnames_ref[j], l))
  }
  if lang() is Ocaml {
    record_iter_references(do_term, ind.ind_kind)
  }
  ind.ind_packets.eachi((i, p) => packet_iter(i, p))
}

///|
/// [decl_iter_references do_term do_cons do_type d]
pub fn decl_iter_references(
  do_term : DoRef,
  do_cons : DoRef,
  do_type : DoRef,
  d : MlDecl,
) -> Unit {
  let type_iter = (t : MlType) => type_iter_references(do_type, t)
  let ast_iter = (a : MlAst) => {
    ast_iter_references(do_term, do_cons, do_type, a)
  }
  match d {
    Dind(ind) => ind_iter_references(do_term, do_cons, do_type, ind)
    Dtype(r, _, t) => {
      do_type(r)
      type_iter(t)
    }
    Dterm(r, a, t) => {
      do_term(r)
      ast_iter(a)
      type_iter(t)
    }
    Dfix(rv, c, t) => {
      rv.each(do_term)
      c.each(ast_iter)
      t.each(type_iter)
    }
  }
}

///|
/// [spec_iter_references do_term do_cons do_type s]
pub fn spec_iter_references(
  do_term : DoRef,
  do_cons : DoRef,
  do_type : DoRef,
  s : MlSpec,
) -> Unit {
  match s {
    Sind(ind) => ind_iter_references(do_term, do_cons, do_type, ind)
    Stype(r, _, ot) => {
      do_type(r)
      match ot {
        Some(t) => type_iter_references(do_type, t)
        None => ()
      }
    }
    Sval(r, t) => {
      do_term(r)
      type_iter_references(do_type, t)
    }
  }
}

// Searching occurrences of a particular term (no lifting done).

///|
/// [exception Found] (private)
priv suberror ModuFound

///|
/// [ast_search f a]
fn ast_search(f : (MlAst) -> Bool raise?, a : MlAst) -> Unit raise {
  if f(a) {
    raise ModuFound
  } else {
    ast_iter(x => ast_search(f, x), a)
  }
}

///|
/// [decl_ast_search f d]
fn decl_ast_search(f : (MlAst) -> Bool raise?, d : MlDecl) -> Unit raise {
  match d {
    Dterm(_, a, _) => ast_search(f, a)
    Dfix(_, c, _) => c.each(a => ast_search(f, a))
    _ => ()
  }
}

///|
/// [struct_ast_search f s] for a predicate [f] which may raise.
fn modu_struct_ast_search(
  f : (MlAst) -> Bool raise?,
  s : MlStructure,
) -> Bool raise {
  struct_iter(d => decl_ast_search(f, d), _ => (), _ => (), s) catch {
    ModuFound => return true
    e => raise e
  }
  false
}

///|
/// [struct_ast_search f s]
pub fn struct_ast_search(f : (MlAst) -> Bool, s : MlStructure) -> Bool {
  modu_struct_ast_search(f, s) catch {
    _ => abort("struct_ast_search: impossible error")
  }
}

///|
/// [type_search f t]
fn type_search(f : (MlType) -> Bool, t : MlType) -> Unit raise ModuFound {
  match t {
    Tarr(a, b) => {
      type_search(f, a)
      type_search(f, b)
    }
    Tglob(_, l) => l.each(t => type_search(f, t))
    u => if f(u) { raise ModuFound }
  }
}

///|
/// [decl_type_search f d]
fn decl_type_search(f : (MlType) -> Bool, d : MlDecl) -> Unit raise ModuFound {
  match d {
    Dind({ ind_packets: p, .. }) =>
      p.each(pk => pk.ip_types.each(l => l.each(t => type_search(f, t))))
    Dterm(_, _, u) => type_search(f, u)
    Dfix(_, _, v) => v.each(t => type_search(f, t))
    Dtype(_, _, u) => type_search(f, u)
  }
}

///|
/// [spec_type_search f s]
fn spec_type_search(f : (MlType) -> Bool, s : MlSpec) -> Unit raise ModuFound {
  match s {
    Sind({ ind_packets: p, .. }) =>
      p.each(pk => pk.ip_types.each(l => l.each(t => type_search(f, t))))
    Stype(_, _, ot) =>
      match ot {
        Some(t) => type_search(f, t)
        None => ()
      }
    Sval(_, u) => type_search(f, u)
  }
}

///|
/// [struct_type_search f s]
pub fn struct_type_search(f : (MlType) -> Bool, s : MlStructure) -> Bool {
  struct_iter(
    d => decl_type_search(f, d),
    sp => spec_type_search(f, sp),
    _ => (),
    s,
  ) catch {
    ModuFound => return true
  }
  false
}

// Generating the signature.

///|
/// [msig_of_ms ms]
fn msig_of_ms(ms : MlModuleStructure) -> MlModuleSig {
  match ms {
    Empty => @list.List([])
    More((l, SEdecl(Dind(i))), tail=ms) =>
      msig_of_ms(ms).prepend((l, Spec(Sind(i))))
    More((l, SEdecl(Dterm(r, _, t))), tail=ms) =>
      msig_of_ms(ms).prepend((l, Spec(Sval(r, t))))
    More((l, SEdecl(Dtype(r, v, t))), tail=ms) =>
      msig_of_ms(ms).prepend((l, Spec(Stype(r, v, Some(t)))))
    More((l, SEdecl(Dfix(rv, _, tv))), tail=ms) => {
      let mut msig = msig_of_ms(ms)
      for i = rv.length() - 1; i >= 0; i = i - 1 {
        msig = msig.prepend((l, Spec(Sval(rv[i], tv[i]))))
      }
      msig
    }
    More((l, SEmodule(m)), tail=ms) =>
      msig_of_ms(ms).prepend((l, Smodule(m.ml_mod_type)))
    More((l, SEmodtype(m)), tail=ms) => msig_of_ms(ms).prepend((l, Smodtype(m)))
  }
}

///|
/// [signature_of_structure s]
pub fn signature_of_structure(s : MlStructure) -> MlSignature {
  s.map(x => (x.0, msig_of_ms(x.1)))
}

///|
/// [mtyp_of_mexpr e]
pub fn mtyp_of_mexpr(e : MlModuleExpr) -> MlModuleType {
  match e {
    MEfunctor(id, ty, e) => MTfunsig(id, ty, mtyp_of_mexpr(e))
    MEstruct(mp, str) => MTsig(mp, msig_of_ms(str))
    _ => abort("mtyp_of_mexpr: assert false")
  }
}

// Searching one [ml_decl] in a [ml_structure] by its [global_reference]

///|
/// [is_modular]
fn is_modular(se : MlStructureElem) -> Bool {
  match se {
    SEdecl(_) => false
    SEmodule(_) | SEmodtype(_) => true
  }
}

///|
/// [search_structure l m fields] ([None] for [Not_found])
fn search_structure(
  l : String,
  m : Bool,
  fields : MlModuleStructure,
) -> MlStructureElem? {
  match fields {
    Empty => None
    More((lab, d), ..) if lab == l && is_modular(d) == m => Some(d)
    More((_, SEdecl(Dfix(rv, _, _)) as d), ..) if !m &&
      rv.iter().any(r => label_of_r(r) == l) => Some(d)
    More(_, tail=fields) => search_structure(l, m, fields)
  }
}

///|
/// The anomaly of [get_decl_in_structure].
fn[T] modu_not_found() -> T {
  abort("Anomaly: reference not found in extracted structure.")
}

///|
/// [get_decl_in_structure r struc]
pub fn get_decl_in_structure(r : Global, struc : MlStructure) -> MlDecl raise {
  let (base_mp, ll) = labels_of_ref(r)
  if !at_toplevel(base_mp) {
    error_not_visible(r)
  }
  let sel = match struc.lookup(base_mp) {
    Some(sel) => sel
    None => modu_not_found()
  }
  fn go(ll : @list.List[String], sel : MlModuleStructure) -> MlDecl raise {
    match ll {
      Empty => abort("get_decl_in_structure: assert false")
      More(l, tail=ll) =>
        match search_structure(l, !ll.is_empty(), sel) {
          None => modu_not_found()
          Some(SEdecl(d)) => d
          Some(SEmodtype(_)) => abort("get_decl_in_structure: assert false")
          Some(SEmodule(m)) => {
            fn aux(me : MlModuleExpr) -> MlDecl raise {
              match me {
                MEstruct(_, sel) => go(ll, sel)
                MEfunctor(_, _, sel) => aux(sel)
                MEident(_) | MEapply(_) => error_not_visible(r)
              }
            }

            aux(m.ml_mod_expr)
          }
        }
    }
  }

  go(ll, sel)
}

// Optimization of a [ml_structure].
//
// Some transformations of ML terms. [optimize_struct] simplify all beta
// redexes (when the argument does not occur, it is just thrown away; when
// it occurs exactly once it is substituted; otherwise a let-in redex is
// created for clarity) and iota redexes, plus some other optimizations.

///|
/// [dfix_to_mlfix rv av i]
fn dfix_to_mlfix(rv : Array[Global], av : Array[MlAst], i : Int32) -> MlAst {
  fn make_subst(
    n : Int32,
    s : @sorted_map.SortedMap[Global, Int32],
  ) -> @sorted_map.SortedMap[Global, Int32] {
    if n < 0 {
      s
    } else {
      make_subst(n - 1, s.insert(rv[n], n + 1))
    }
  }

  let s = make_subst(rv.length() - 1, @sorted_map.SortedMap::empty())
  fn subst(n : Int32, t : MlAst) -> MlAst {
    match t {
      MLglob(refe) =>
        match s.get(refe) {
          Some(k) => MLrel(n + k)
          None => t
        }
      _ => ast_map_lift(subst, n, t)
    }
  }

  let ids = rv.map(label_of_r)
  let c = av.map(a => subst(0, a))
  MLfix(i, ids, c)
}

///|
/// [optim_se table top to_appear s l]: applies the [normalize] function
/// everywhere and does the inlining of code. The inlined functions are
/// kept for the moment in order to preserve the global interface, later
/// [depcheck_se] will get rid of them if possible.
fn optim_se(
  table : Table,
  top : Bool,
  to_appear : @list.List[Global],
  s : Ref[@sorted_map.SortedMap[Global, MlAst]],
  l : MlModuleStructure,
) -> MlModuleStructure {
  match l {
    Empty => @list.List([])
    More((l, SEdecl(Dterm(r, a, t))), tail=lse) => {
      let a = normalize(ast_glob_subst(s.val, a))
      let i = inline(table, r, a)
      if i {
        s.val = s.val.insert(r, a)
      }
      let d = match dump_unused_vars(optimize_fix(a)) {
        MLfix(0, _, [c]) => Dfix([r], [ast_subst(MLglob(r), c)], [t])
        a => Dterm(r, a, t)
      }
      optim_se(table, top, to_appear, s, lse).prepend((l, SEdecl(d)))
    }
    More((l, SEdecl(Dfix(rv, av, tv))), tail=lse) => {
      let av = av.map(a => normalize(ast_glob_subst(s.val, a)))
      // This fake body ensures that no fixpoint will be auto-inlined.
      let fake_body = MLfix(0, [], [])
      for i in 0..<rv.length() {
        if inline(table, rv[i], fake_body) {
          s.val = s.val.insert(rv[i], dfix_to_mlfix(rv, av, i))
        }
      }
      let av_ = av.map(dump_unused_vars)
      optim_se(table, top, to_appear, s, lse).prepend(
        (l, SEdecl(Dfix(rv, av_, tv))),
      )
    }
    More((l, SEmodule(m)), tail=lse) => {
      let m = {
        ..m,
        ml_mod_expr: optim_me(table, to_appear, s, m.ml_mod_expr),
      }
      optim_se(table, top, to_appear, s, lse).prepend((l, SEmodule(m)))
    }
    More(se, tail=lse) => optim_se(table, top, to_appear, s, lse).prepend(se)
  }
}

///|
/// [optim_me table to_appear s me]
fn optim_me(
  table : Table,
  to_appear : @list.List[Global],
  s : Ref[@sorted_map.SortedMap[Global, MlAst]],
  me : MlModuleExpr,
) -> MlModuleExpr {
  match me {
    MEstruct(msid, lse) =>
      MEstruct(msid, optim_se(table, false, to_appear, s, lse))
    MEident(_) as me => me
    MEapply(me, me_) => {
      // OCaml evaluates the constructor arguments right to left
      let me_ = optim_me(table, to_appear, s, me_)
      MEapply(optim_me(table, to_appear, s, me), me_)
    }
    MEfunctor(mbid, mt, me) =>
      MEfunctor(mbid, mt, optim_me(table, to_appear, s, me))
  }
}

// After these optimisations, some dependencies may not be needed anymore.
// For non-library extraction, we recompute a minimal set of dependencies
// for first-level definitions (no module pruning yet).

///|
/// [base_r r]
fn base_r(r : Global) -> Global {
  match r.glob {
    ConstRef(_) => r
    IndRef(ind) => { glob: IndRef({ mind: ind.mind, idx: 0, }), inst: r.inst, }
    ConstructRef(c) =>
      { glob: IndRef({ mind: c.ind.mind, idx: 0, }), inst: r.inst, }
    _ => abort("base_r: assert false")
  }
}

///|
/// [needed]
priv struct ModuNeeded {
  needed_mp : @sorted_set.SortedSet[@kernel.ModPath]
  needed_rf : @sorted_set.SortedSet[Global]
}

///|
/// [add_needed nd r]
fn add_needed(nd : Ref[ModuNeeded], r : Global) -> Unit {
  nd.val = { ..nd.val, needed_rf: nd.val.needed_rf.insert(base_r(r)), }
}

///|
/// [add_needed_mp nd mp]
fn add_needed_mp(nd : Ref[ModuNeeded], mp : @kernel.ModPath) -> Unit {
  nd.val = { ..nd.val, needed_mp: nd.val.needed_mp.insert(mp), }
}

///|
/// [found_needed nd r]
fn found_needed(nd : Ref[ModuNeeded], r : Global) -> Unit {
  nd.val = { ..nd.val, needed_rf: nd.val.needed_rf.remove(base_r(r)), }
}

///|
/// [is_needed nd r]
fn is_needed(nd : ModuNeeded, r : Global) -> Bool {
  let r = base_r(r)
  nd.needed_rf.contains(r) || nd.needed_mp.contains(modpath_of_r(r))
}

///|
/// [declared_refs d]
fn declared_refs(d : MlDecl) -> @list.List[Global] {
  match d {
    Dind(p) => @list.List::singleton(p.ind_packets[0].ip_typename_ref)
    Dtype(r, _, _) => @list.List::singleton(r)
    Dterm(r, _, _) => @list.List::singleton(r)
    Dfix(rv, _, _) => @list.List(rv)
  }
}

///|
/// [compute_deps_decl nd decl]: computes the dependencies of a
/// declaration, except in case of custom extraction.
fn compute_deps_decl(nd : Ref[ModuNeeded], decl : MlDecl) -> Unit {
  let add_needed = (r : Global) => add_needed(nd, r)
  match decl {
    Dind(ind) =>
      // Todo Later : avoid dependencies when Extract Inductive
      ind_iter_references(add_needed, add_needed, add_needed, ind)
    Dtype(r, _, t) => if !is_custom(r) { type_iter_references(add_needed, t) }
    Dterm(r, u, t) => {
      type_iter_references(add_needed, t)
      if !is_custom(r) {
        ast_iter_references(add_needed, add_needed, add_needed, u)
      }
    }
    Dfix(_) as d => decl_iter_references(add_needed, add_needed, add_needed, d)
  }
}

///|
/// [compute_deps_spec nd spc]
fn compute_deps_spec(nd : Ref[ModuNeeded], spc : MlSpec) -> Unit {
  let add_needed = (r : Global) => add_needed(nd, r)
  match spc {
    Sind(ind) =>
      // Todo Later : avoid dependencies when Extract Inductive
      ind_iter_references(add_needed, add_needed, add_needed, ind)
    Stype(r, _, t) =>
      if !is_custom(r) {
        match t {
          Some(t) => type_iter_references(add_needed, t)
          None => ()
        }
      }
    Sval(_, t) => type_iter_references(add_needed, t)
  }
}

///|
/// [depcheck_se table nd l]
fn depcheck_se(
  table : Table,
  nd : Ref[ModuNeeded],
  l : MlModuleStructure,
) -> MlModuleStructure {
  match l {
    Empty => @list.List([])
    More((l, SEdecl(d)) as t, tail=se) => {
      let se_ = depcheck_se(table, nd, se)
      let refs = declared_refs(d)
      let refs_ = refs.filter(r => is_needed(nd.val, r))
      if refs_.is_empty() {
        refs.each(r => remove_info_axiom(table, r.glob))
        refs.each(r => remove_opaque(table, r.glob))
        se_
      } else {
        refs_.each(r => found_needed(nd, r))
        // Hack to avoid extracting unused part of a Dfix
        match d {
          Dfix(rv, _, tys) if refs_.all(is_custom) => {
            let trms_ = Array::make(rv.length(), MLexn("UNUSED"))
            se_.prepend((l, SEdecl(Dfix(rv, trms_, tys))))
          }
          _ => {
            compute_deps_decl(nd, d)
            se_.prepend(t)
          }
        }
      }
    }
    More(t, tail=se) => {
      let se_ = depcheck_se(table, nd, se)
      let iter_decl = (d : MlDecl) => compute_deps_decl(nd, d)
      let iter_spec = (s : MlSpec) => compute_deps_spec(nd, s)
      let iter_mp = (mp : @kernel.ModPath) => add_needed_mp(nd, mp)
      se_iter(iter_decl, iter_spec, iter_mp, t)
      se_.prepend(t)
    }
  }
}

///|
/// [depcheck_struct table nd l]
fn depcheck_struct(
  table : Table,
  nd : Ref[ModuNeeded],
  l : MlStructure,
) -> MlStructure {
  match l {
    Empty => @list.List([])
    More((mp, lse), tail=struc) => {
      let struc_ = depcheck_struct(table, nd, struc)
      let lse_ = depcheck_se(table, nd, lse)
      if lse_.is_empty() {
        struc_
      } else {
        struc_.prepend((mp, lse_))
      }
    }
  }
}

///|
/// [exception RemainingImplicit of kill_reason] (private)
priv suberror ModuRemainingImplicit {
  ModuRemainingImplicit(KillReason)
}

///|
/// [check_for_remaining_implicits struc]
fn check_for_remaining_implicits(struc : MlStructure) -> Unit raise {
  let check = (a : MlAst) => {
    match a {
      MLdummy(Kimplicit(_) as k) => raise ModuRemainingImplicit(k)
      _ => false
    }
  }
  ignore(modu_struct_ast_search(check, struc)) catch {
    ModuRemainingImplicit(k) => err_or_warn_remaining_implicit(k)
    e => raise e
  }
}

///|
/// [optimize_struct table to_appear struc]: the second argument is the
/// list of objects we want to appear.
pub fn optimize_struct(
  table : State,
  to_appear : (@list.List[Global], @list.List[@kernel.ModPath]),
  struc : MlStructure,
) -> MlStructure raise {
  let subst : Ref[@sorted_map.SortedMap[Global, MlAst]] = Ref(
    @sorted_map.SortedMap::empty(),
  )
  let opt_struc = struc.map(x => {
    let (mp, lse) = x
    (mp, optim_se(table.get_table(), true, to_appear.0, subst, lse))
  })
  let mini_struc = if table.get_library() {
    opt_struc.filter(x => !x.1.is_empty())
  } else {
    let nd = Ref({
      needed_mp: @sorted_set.SortedSet::empty(),
      needed_rf: @sorted_set.SortedSet::empty(),
    })
    to_appear.0.each(r => add_needed(nd, r))
    to_appear.1.each(mp => add_needed_mp(nd, mp))
    depcheck_struct(table.get_table(), nd, opt_struc)
  }
  check_for_remaining_implicits(mini_struc)
  mini_struc
}
