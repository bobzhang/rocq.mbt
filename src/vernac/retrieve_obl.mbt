// Port of vernac/retrieveObl.ml (and .mli): retrieval of Program
// obligations from an evar map.
//
// - Get types of existentials ;
// - Flatten dependency tree (prefix order) ;
// - Replace existentials by de Bruijn indices in term, applied to the right
//   arguments ;
// - Apply term prefixed by quantification on "existentials".
//
// Deviations:
// - [obligation_info] is [ObligationInfo], an array of tuples
//   [(name, type, (loc, evar kind), (force status, status), dependencies,
//   tactic)] as upstream; [Int.Set.t] is [SortedSet[Int]], [Evar.Set.t] is
//   [SortedSet[Int]].
// - [obligation_name_lifter] is [ObligationNameLifter], an uncurried
//   non-raising function [(idf, c) => ...] (OCaml: curried); [idf] cannot
//   raise.
// - The [evnames] component of the result is an [Array] (OCaml: a list),
//   in the same order.
// - The private record [oblinfo] is [RoblOblinfo].
// - Uncaught OCaml failures are aborts: the "eterm" anomaly of
//   [subst_evar_constr] on an unknown evar, the [Invalid_argument] raised by
//   [evar_dependencies] on a cyclic evar map, [CList.chop]/[CList.firstn]
//   failures and [Not_found] from [Evd.find_undefined].

///|
/// RetrieveObl.obligation_info: ident, type, location of the original evar,
/// (opaque or transparent, expand or define), dependencies as indexes into
/// the array, tactic to solve it.
pub type ObligationInfo = Array[
  (
    String,
    @kernel.Constr,
    (@lib.Loc?, @engine.EvarKind),
    (Bool, @engine.ObligationDefinitionStatus),
    @sorted_set.SortedSet[Int32],
    @engine.Tactic[Unit]?,
  ),
]

///|
/// RetrieveObl.obligation_name_lifter
pub type ObligationNameLifter = ((String) -> @kernel.Constr, @kernel.Constr) -> @kernel.Constr

///|
/// RetrieveObl.check_evars: every undefined evar of [evm] must be an
/// obligation evar.
pub fn check_evars(env : @kernel.Env, evm : @engine.EvarMap) -> Unit raise {
  for key, evi in evm.undefined_map() {
    if evm.is_obligation_evar(key) {
      ()
    } else {
      let (loc, _k) = @engine.evar_source(evi)
      @pretyping.error_unsolvable_implicit(loc?, env, evm, key, None)
    }
  }
}

///|
priv struct RoblOblinfo {
  ev_name : (Int32, String)
  ev_hyps : @list.List[@kernel.NamedDecl]
  ev_status : (Bool, @engine.ObligationDefinitionStatus)
  ev_chop : Int32?
  ev_src : (@lib.Loc?, @engine.EvarKind)
  ev_typ : @kernel.Constr
  ev_tac : @engine.Tactic[Unit]?
  ev_deps : @sorted_set.SortedSet[Int32]
}

///|
fn robl_succfix(p : (Int32, @list.List[Int32])) -> (Int32, @list.List[Int32]) {
  let (depth, fixrels) = p
  (depth + 1, fixrels.map(x => x + 1))
}

///|
fn robl_assoc_evar(
  id : Int32,
  evs : @list.List[(Int32, RoblOblinfo)],
) -> RoblOblinfo? {
  for p in evs {
    if p.0 == id {
      return Some(p.1)
    }
  }
  None
}

///|
/// [subst_evar_constr evm evs n idf t]: substitute evar references in [t]
/// using de Bruijn indices, where [n] binders were passed through. Returns
/// the substituted term, the obligation indices seen and the names of the
/// obligations applied to a recursive call (to be made transparent).
fn robl_subst_evar_constr(
  evm : @engine.EvarMap,
  evs : @list.List[(Int32, RoblOblinfo)],
  _n : Int32,
  idf : (String) -> @kernel.Constr,
  t : @kernel.Constr,
) -> (
  @kernel.Constr,
  @sorted_set.SortedSet[Int32],
  @sorted_set.SortedSet[String],
) {
  let seen : Ref[@sorted_set.SortedSet[Int32]] = Ref(
    @sorted_set.SortedSet::empty(),
  )
  let transparent : Ref[@sorted_set.SortedSet[String]] = Ref(
    @sorted_set.SortedSet::empty(),
  )
  fn substrec(
    acc : (Int32, @list.List[Int32]),
    c : @kernel.Constr,
  ) -> @kernel.Constr {
    let (depth, fixrels) = acc
    match @engine.kind(evm, c) {
      Evar(k, args) => {
        let info = match robl_assoc_evar(k, evs) {
          Some(info) => info
          None =>
            abort(
              "Anomaly: eterm: existential variable " +
              k.to_string() +
              " not found.",
            )
        }
        let (id, idstr) = info.ev_name
        let hyps = info.ev_hyps
        let chop = info.ev_chop
        seen.val = seen.val.insert(id)
        // Evar arguments are created in inverse order,
        // and we must not apply to defined ones (i.e. LetIn's)
        let args = {
          let args = @engine.expand_existential(evm, (k, args))
          let n = match chop {
            None => 0
            Some(c) => c
          }
          // CList.chop n (List.rev args), then List.rev of the right part
          if n > args.length() {
            abort("List.chop")
          }
          args[:args.length() - n].to_owned()
        }
        let args = {
          // aux hyps args []
          let acc : Array[@kernel.Constr] = []
          let mut hyps = hyps
          let mut i = 0
          while true {
            match hyps {
              More(NLocalAssum(_), tail=tlh) if i < args.length() => {
                acc.push(substrec((depth, fixrels), args[i]))
                hyps = tlh
                i = i + 1
              }
              More(NLocalDef(_), tail=tlh) if i < args.length() => {
                hyps = tlh
                i = i + 1
              }
              _ => break
              // failwith "subst_evars: invalid argument"
            }
          }
          acc.rev()
        }
        if args
          .iter()
          .any(x => {
            match @engine.kind(evm, x) {
              Rel(n) => fixrels.contains(n)
              _ => false
            }
          }) {
          transparent.val = transparent.val.insert(idstr)
        }
        @engine.mk_app_e(idf(idstr), args)
      }
      Fix(_) =>
        @engine.map_with_binders_e(
          evm,
          robl_succfix,
          substrec,
          (depth, fixrels.prepend(1)),
          c,
        )
      _ => @engine.map_with_binders_e(evm, robl_succfix, substrec, acc, c)
    }
  }

  let t2 = substrec((0, @list.List([])), t)
  (@engine.to_constr(evm, t2), seen.val, transparent.val)
}

///|
/// [subst_vars acc n t]: substitute variable references in [t] using de
/// Bruijn indices, where [n] binders were passed through.
fn robl_subst_vars(
  acc : @list.List[String],
  _n : Int32,
  t : @kernel.Constr,
) -> @kernel.Constr {
  fn var_index(id : String) -> Int32? {
    let mut i = 1
    for x in acc {
      if x == id {
        return Some(i)
      }
      i = i + 1
    }
    None
  }

  fn substrec(depth : Int32, c : @kernel.Constr) -> @kernel.Constr {
    match c {
      Var(v) =>
        match var_index(v) {
          Some(i) => Rel(depth + i)
          None => c
        }
      // (not in upstream: deep applications by a loop)
      App(_) => @kernel.map_app_spine(c, c => substrec(depth, c))
      _ => @kernel.map_with_binders(x => x + 1, substrec, depth, c)
    }
  }

  substrec(0, t)
}

///|
/// Term.mkNamedProd_or_LetIn
fn robl_mk_named_prod_or_letin(
  decl : @kernel.NamedDecl,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match decl {
    NLocalAssum(id, r, t) =>
      Prod({ name: Name(id), relevance: r, }, t, @kernel.subst_vars([id], c))
    NLocalDef(id, r, b, t) =>
      LetIn(
        { name: Name(id), relevance: r, },
        b,
        t,
        @kernel.subst_vars([id], c),
      )
  }
}

///|
/// [etype_of_evar evm evs hyps concl]: rewrite the type of an evar
/// ([ H1 : t1, ... Hn : tn |- concl ]) to a product: forall H1 : t1, ...,
/// forall Hn : tn, concl. Changes evars and hypothesis references to
/// variable references.
fn robl_etype_of_evar(
  evm : @engine.EvarMap,
  evs : @list.List[(Int32, RoblOblinfo)],
  hyps : @list.List[@kernel.NamedDecl],
  concl : @kernel.Constr,
) -> (
  @kernel.Constr,
  @sorted_set.SortedSet[Int32],
  @sorted_set.SortedSet[String],
) {
  robl_etype_aux(evm, evs, concl, @list.List([]), 0, hyps.rev())
}

///|
fn robl_etype_aux(
  evm : @engine.EvarMap,
  evs : @list.List[(Int32, RoblOblinfo)],
  concl : @kernel.Constr,
  acc : @list.List[String],
  n : Int32,
  l : @list.List[@kernel.NamedDecl],
) -> (
  @kernel.Constr,
  @sorted_set.SortedSet[Int32],
  @sorted_set.SortedSet[String],
) {
  match l {
    More(decl, tail=tl) => {
      let (t1, s, trans) = robl_subst_evar_constr(
        evm,
        evs,
        n,
        @engine.mk_var,
        decl.get_type(),
      )
      let t2 = robl_subst_vars(acc, 0, t1)
      let (rest, s1, trans1) = robl_etype_aux(
        evm,
        evs,
        concl,
        acc.prepend(decl.id()),
        n + 1,
        tl,
      )
      let s1 = s.union(s1)
      let trans1 = trans.union(trans1)
      match decl {
        NLocalDef(id, r, c, _) => {
          let (c1, s2, trans2) = robl_subst_evar_constr(
            evm, evs, n, @engine.mk_var, c,
          )
          let c1 = robl_subst_vars(acc, 0, c1)
          (
            robl_mk_named_prod_or_letin(NLocalDef(id, r, c1, t2), rest),
            s2.union(s1),
            trans2.union(trans1),
          )
        }
        NLocalAssum(id, r, _) =>
          (
            robl_mk_named_prod_or_letin(NLocalAssum(id, r, t2), rest),
            s1,
            trans1,
          )
      }
    }
    Empty => {
      let (t1, s, trans) = robl_subst_evar_constr(
        evm, evs, n, @engine.mk_var, concl,
      )
      (robl_subst_vars(acc, 0, t1), s, trans)
    }
  }
}

///|
/// [trunc_named_context n ctx]: drop the [n] oldest declarations.
fn robl_trunc_named_context(
  n : Int32,
  ctx : @list.List[@kernel.NamedDecl],
) -> @list.List[@kernel.NamedDecl] {
  let len = ctx.length()
  let k = len - n
  // CList.firstn fails on a negative count or one above the length
  if k < 0 || k > len {
    abort("firstn")
  }
  ctx.take(k)
}

///|
fn robl_chop_product(n : Int32, t : @kernel.Constr) -> @kernel.Constr? {
  if n == 0 {
    Some(t)
  } else {
    match t {
      Prod(_, _, b) =>
        if @kernel.noccurn(1, b) {
          robl_chop_product(n - 1, @kernel.lift(-1, b))
        } else {
          None
        }
      _ => None
    }
  }
}

///|
fn robl_evar_dependencies(
  evm : @engine.EvarMap,
  oev : Int32,
) -> @sorted_set.SortedSet[Int32] raise {
  fn one_step(
    deps : @sorted_set.SortedSet[Int32],
  ) -> @sorted_set.SortedSet[Int32] raise {
    let mut s = deps
    for ev in deps {
      let evi = evm.find_undefined(ev)
      let deps1 = @engine.evars_of_filtered_evar_info(evm, evi)
      if deps1.contains(oev) {
        abort(
          "Ill-formed evar map: cycle detected for evar " +
          @lib.string_of_ppcmds(@lib.str("?X" + oev.to_string())),
        )
      } else {
        s = deps1.union(s)
      }
    }
    s
  }

  let mut deps = @sorted_set.SortedSet::singleton(oev)
  while true {
    let deps1 = one_step(deps)
    if deps.equal(deps1) {
      return deps
    }
    deps = deps1
  }
  deps
}

///|
fn robl_move_after(
  obl : (Int32, @engine.EvarInfo, @sorted_set.SortedSet[Int32]),
  l : @list.List[(Int32, @engine.EvarInfo, @sorted_set.SortedSet[Int32])],
) -> @list.List[(Int32, @engine.EvarInfo, @sorted_set.SortedSet[Int32])] {
  let (id, _, deps) = obl
  robl_move_after_aux(obl, deps.remove(id), l)
}

///|
fn robl_move_after_aux(
  obl : (Int32, @engine.EvarInfo, @sorted_set.SortedSet[Int32]),
  restdeps : @sorted_set.SortedSet[Int32],
  l : @list.List[(Int32, @engine.EvarInfo, @sorted_set.SortedSet[Int32])],
) -> @list.List[(Int32, @engine.EvarInfo, @sorted_set.SortedSet[Int32])] {
  match l {
    More(obl1, tail=tl) => {
      let restdeps1 = restdeps.remove(obl1.0)
      if restdeps1.is_empty() {
        tl.prepend(obl).prepend(obl1)
      } else {
        robl_move_after_aux(obl, restdeps1, tl).prepend(obl1)
      }
    }
    Empty => @list.List([obl])
  }
}

///|
fn robl_sort_dependencies(
  evl : @list.List[(Int32, @engine.EvarInfo, @sorted_set.SortedSet[Int32])],
) -> @list.List[(Int32, @engine.EvarInfo, @sorted_set.SortedSet[Int32])] {
  let mut l = evl
  let mut found : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::empty()
  let mut list : @list.List[
    (Int32, @engine.EvarInfo, @sorted_set.SortedSet[Int32]),
  ] = @list.List([])
  while true {
    match l {
      More(obl, tail=tl) => {
        let (id, _, deps) = obl
        let found1 = found.union(@sorted_set.SortedSet::singleton(id))
        if deps.is_subset(found1) {
          l = tl
          found = found1
          list = list.prepend(obl)
        } else {
          l = robl_move_after(obl, tl)
        }
      }
      Empty => break
    }
  }
  list.rev()
}

///|
/// RetrieveObl.retrieve_obligations: [retrieve_obligations env id sigma fs
/// body type ~deps? ~status?] returns [(obls, (evnames, evmap), nbody,
/// ntype)], a list of obligations built from evars in [body, type].
///
/// [fs] is the number of function prototypes to try to clear from evars
/// contexts. [evnames, evmap] is the list of names / substitution functions
/// used to program with holes. This is not used in Rocq, but in the
/// equations plugin; [evnames] is actually redundant with the information
/// contained in [obls].
pub fn retrieve_obligations(
  env : @kernel.Env,
  name : String,
  evm : @engine.EvarMap,
  fs : Int32,
  t : @kernel.Constr,
  ty : @kernel.Constr,
  deps? : @sorted_set.SortedSet[Int32],
  status? : @engine.ObligationDefinitionStatus,
) -> (
  ObligationInfo,
  (Array[(Int32, String)], ObligationNameLifter),
  @kernel.Constr,
  @kernel.Constr,
) raise {
  // 'Serialize' the evars
  let nc = env.named_context()
  let nc_len = nc.length()
  let evm = @engine.nf_evar_map_undefined(evm)
  let evl = evm.undefined_map()
  let evl = match deps {
    None => evl
    Some(deps) => evl.filter((ev, _) => deps.contains(ev))
  }
  let evl = @list.List(evl.to_array())
  let evl = evl.map(p => (p.0, p.1, robl_evar_dependencies(evm, p.0)))
  let sevl = robl_sort_dependencies(evl)
  let evl = sevl.map(p => (p.0, p.1))
  let evn = {
    // List.rev_map with a counter incremented in list order
    let mut i = -1
    let mut res : @list.List[(Int32, (Int32, String), @engine.EvarInfo)] = @list.List([],
    )
    for p in evl {
      let (id, ev) = p
      i = i + 1
      res = res.prepend(
        (id, (i, name + "_obligation_" + (i + 1).to_string()), ev),
      )
    }
    res
  }
  let evts = {
    // Remove existential variables in types and build the corresponding
    // products. List.fold_right: the last element of [evn] first.
    let mut evs : @list.List[(Int32, RoblOblinfo)] = @list.List([])
    for p in evn.to_array().rev() {
      let (id, (n, nstr), ev) = p
      let hyps = @engine.evar_filtered_context(ev)
      // XXX ignore vars based on secvar status + names of recursive functions
      // instead of length of global context + number of recursive functions
      let hyps = robl_trunc_named_context(nc_len, hyps)
      let (evtyp, deps, _transp) = robl_etype_of_evar(
        evm,
        evs,
        hyps,
        @engine.evar_concl(ev),
      )
      let (evtyp, hyps, chop) = match robl_chop_product(fs, evtyp) {
        Some(t) => (t, robl_trunc_named_context(fs, hyps), fs)
        None => (evtyp, hyps, 0)
      }
      let (loc, k) = @engine.evar_source(evm.find_undefined(id))
      let status = match k {
        QuestionMark({ qm_obligation: o, .. }) => o
        _ =>
          match status {
            Some(o) => o
            None => Define(!@pretyping.get_proofs_transparency())
          }
      }
      let (force_status, status, chop) = match status {
        Define(true) as stat =>
          if chop != fs {
            (true, @engine.ObligationDefinitionStatus::Define(false), None)
          } else {
            (false, stat, Some(chop))
          }
        s => (false, s, None)
      }
      let info : RoblOblinfo = {
        ev_name: (n, nstr),
        ev_hyps: hyps,
        ev_status: (force_status, status),
        ev_chop: chop,
        ev_src: (loc, k),
        ev_typ: evtyp,
        ev_deps: deps,
        ev_tac: None,
      }
      evs = evs.prepend((id, info))
    }
    evs
  }
  let (t1, _, transparent) = robl_subst_evar_constr(
    evm, evts, 0, @engine.mk_var, t,
  )
  // Substitute evar refs in the term by variables
  let (ty, _, _) = robl_subst_evar_constr(evm, evts, 0, @engine.mk_var, ty)
  let evars = evts.map(p => {
    let info = p.1
    let (_, name) = info.ev_name
    let (force_status, status) = info.ev_status
    let (force_status, status) = match status {
      Define(true) if transparent.contains(name) =>
        (true, @engine.ObligationDefinitionStatus::Define(false))
      _ => (force_status, status)
    }
    (
      name,
      info.ev_typ,
      info.ev_src,
      (force_status, status),
      info.ev_deps,
      info.ev_tac,
    )
  })
  let evnames = evts.map(p => (p.0, p.1.ev_name.1)).to_array()
  let evmap : ObligationNameLifter = (f, c) => {
    robl_subst_evar_constr(evm, evts, 0, f, c).0
  }
  (evars.rev().to_array(), (evnames, evmap), t1, ty)
}
