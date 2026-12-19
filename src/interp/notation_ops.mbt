// Port of interp/notation_ops.ml: utilities on [notation_constr], translation
// back and forth between [glob_constr] and [notation_constr], substitution,
// and matching of a [glob_constr] / [cases_pattern] against a notation.
//
// Deviations:
// * Split in notation_ops.mbt (utilities, comparison, re-interpretation as a
//   glob_constr), notation_ops_part2.mbt (glob_constr -> notation_constr,
//   substitution) and notation_ops_part3.mbt (matching).
// * [exception No_match] is the public suberror [NoMatch] (it is in the
//   .mli and caught by Reserve / Constrextern). The private exceptions are
//   private suberrors: [Exit] / [Invalid_argument] / [Option.Heterogeneous]
//   of [compare_notation_constr] are [NopsCmpError::{NopsExit,
//   NopsInvalid}] (caught exactly as in OCaml: only [Exit] in the "new
//   iteration or tail" retry, everything at the top level); the uncaught
//   [Failure "hd"] of [List.hd !tail] is [NopsHd], re-raised as
//   [Failure("hd")] at the top level;
//   [Not_found] of [split_at_recursive_part] / [compare_recursive_parts] is
//   [NopsNotFound]; [OnlyTrailingLetIns] is [NopsOnlyTrailingLetIns];
//   [Failure "Not equal"] of [fold_cases_pattern_eq] is [NopsNotEqual];
//   [Failure] of [List.chop] / [List.sep_first] is [NopsFailure] (caught by
//   [Reserve.revert_reserved_type] as OCaml catches [Failure _]).
// * [Not_found] of [Id.Map.find] + [get_term] / [get_pattern] /
//   [get_binders] in the [bind_*] functions is an [Option] lookup
//   ([nops_find_term] etc.); where OCaml lets it escape (after a successful
//   iteration match) it is an [abort]. [Invalid_argument] escaping from
//   [List.fold_left2] / [List.fold_left2_map] / [List.map2] on lists of
//   different lengths is [@clib.InvalidArgument], which the matchers let
//   through (they catch only [NoMatch]).
// * [binder_status_fun] is the struct [BinderStatusFun[A]] (non-raising
//   fields); [default_binder_status_fun] is a function.
// * The callbacks [g] / [f] of [glob_constr_of_notation_constr_with_binders]
//   may raise any error ([raise]), as the function itself raises user
//   errors. [glob_constr_of_notation_constr] cannot fail (its binder
//   function is the identity) and is non-raising.
// * [make_iterated_pairs] works on the regular representation of
//   [notation_raw_type] (see [NotationRawLeaf] in notation_term.mbt): the
//   pairs are flattened at the leaves ([nops_raw_leaf_names]).
// * [set_temporary_memory] in [match_extended_binders] is a local value.
// * OCaml's right-to-left evaluation of tuple/constructor arguments is
//   reproduced in [glob_constr_of_notation_constr_with_binders], whose
//   callback interns the notation arguments (its order shows in the .glob
//   files). Elsewhere it is not (it only affects which of two user errors
//   is reported first, and the order of the list of collected variables,
//   which is only used as a set).
// * [GlobRef.CanOrd.equal], [Construct.CanOrd.equal], [Ind.CanOrd.equal] are
//   structural equalities; [Uint63.equal] / [Pstring.equal] are [==];
//   [Float64.equal] is [@kernel.float64_equal].

///|
/// [constr_lowest_level]: equivalent to an entry "in constr at level 0";
/// used for coercion to constr.
pub let constr_lowest_level : NotationEntryLevel = {
  notation_entry: InConstrEntry,
  notation_level: 0,
}

///|
/// [constr_some_level]: equivalent to "x constr" in a subentry, at highest
/// level.
pub let constr_some_level : NotationEntryRelativeLevel = {
  notation_subentry: InConstrEntry,
  notation_relative_level: LevelSome,
  notation_position: None,
}

///|
/// [ldots_var]: name of the special identifier used to encode recursive
/// notations.
pub let ldots_var : String = ".."

///|
/// [alpha_conversion_map]
priv struct NopsAlpha {
  // the actual binding variables accumulated; e.g. when matching
  // "fun x => t" with "fun '(y,z) => t'", we accumulate y and z; used for
  // avoiding collisions with global names
  actualvars : @sorted_set.SortedSet[String]
  // the matching between binders of the pattern unbound in the notation
  // and actual binders of the term to match
  staticbinders : @list.List[(@kernel.Name, String)]
  // the renaming to do between binder variables bound several times
  renaming : @list.List[(String, String)]
}

///|
/// [alpha_var id1 id2 l]: check if [id1], in the actual term, matches
/// [id2], in the pattern, up to the static alpha-renaming obtained by
/// matching the context of the pattern with the actual names of the term.
fn nops_alpha_var(
  id1 : String,
  id2 : String,
  l : @list.List[(@kernel.Name, String)],
) -> Bool {
  match l {
    More((Name(i1), i2), tail=_) if i1 == id1 => i2 == id2
    More((i1, i2), tail=_) if i2 == id2 => i1 == Name(id1)
    More(_, tail=idl) => nops_alpha_var(id1, id2, idl)
    Empty => id1 == id2
  }
}

///|
/// [replace_var i j var]: used to update the notation variable with the
/// local variables used in NList and NBinderList, since the iterator has
/// its own variable.
fn nops_replace_var(
  i : String,
  j : String,
  vs : @list.List[String],
) -> @list.List[String] {
  vs.filter(y => y != i).prepend(j)
}

///|
fn nops_eq_rigid(a : @engine.Rigid, b : @engine.Rigid) -> Bool {
  match (a, b) {
    (UnivRigid, UnivRigid) => true
    (UnivFlexible(a), UnivFlexible(b)) => a == b
    _ => false
  }
}

///|
/// [CList.for_all2eq]: [false] on lists of different lengths (OCaml's
/// [List.for_all2] stops at the first [false], then raises
/// [Invalid_argument] if a list is exhausted first).
fn[A, B] nops_for_all2eq(
  f : (A, B) -> Bool raise?,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> Bool raise? {
  match (l1, l2) {
    (Empty, Empty) => true
    (More(a, tail=r1), More(b, tail=r2)) =>
      if f(a, b) {
        nops_for_all2eq(f, r1, r2)
      } else {
        false
      }
    _ => false
  }
}

///|
/// [compare_glob_universe_list_instances lt strictly_lt us1 us2]
fn nops_compare_glob_universe_list_instances(
  lt : Bool,
  strictly_lt : Ref[Bool],
  q1 : (@list.List[@pretyping.GlobQuality], @list.List[@pretyping.GlobLevel]),
  q2 : (@list.List[@pretyping.GlobQuality], @list.List[@pretyping.GlobLevel]),
) -> Bool {
  let (ql1, ul1) = q1
  let (ql2, ul2) = q2
  let is_anon = (q : @pretyping.GlobQuality) => {
    match q {
      GLocalQVar({ v: Anonymous, .. }) => true
      _ => false
    }
  }
  nops_for_all2eq(
    (q1, q2) => {
      match (is_anon(q1), is_anon(q2)) {
        (true, true) => true
        (false, true) => {
          strictly_lt.val = true
          lt
        }
        (true, false) => false
        (false, false) => @pretyping.glob_quality_eq(q1, q2)
      }
    },
    ql1,
    ql2,
  ) &&
  nops_for_all2eq(
    (u1 : @pretyping.GlobLevel, u2 : @pretyping.GlobLevel) => {
      match (u1, u2) {
        (UAnonymous(rigid~), UAnonymous(rigid=rigid2)) =>
          nops_eq_rigid(rigid, rigid2)
        (UNamed(_), UAnonymous(_)) => {
          strictly_lt.val = true
          lt
        }
        (UAnonymous(_), UNamed(_)) => false
        (UNamed(_), UNamed(_)) => @pretyping.glob_level_eq(u1, u2)
      }
    },
    ul1,
    ul2,
  )
}

///|
/// [compare_glob_universe_instances lt strictly_lt us1 us2]: computes
/// [us1 <= us2] when [lt], [us1 = us2] otherwise; [strictly_lt] is set if
/// any part is strictly less.
fn nops_compare_glob_universe_instances(
  lt : Bool,
  strictly_lt : Ref[Bool],
  us1 : @pretyping.GlobInstance?,
  us2 : @pretyping.GlobInstance?,
) -> Bool {
  match (us1, us2) {
    (None, None) => true
    (Some(_), None) => {
      strictly_lt.val = true
      lt
    }
    (None, Some(_)) => false
    (Some(i1), Some(i2)) =>
      i1.extensible_qualities == i2.extensible_qualities &&
      i1.extensible_univlevels == i2.extensible_univlevels &&
      nops_compare_glob_universe_list_instances(
        lt,
        strictly_lt,
        (i1.qualities, i1.univlevels),
        (i2.qualities, i2.univlevels),
      )
  }
}

///|
/// Compute [us1 <= us2], as a boolean.
fn nops_compare_glob_universe_instances_le(
  us1 : @pretyping.GlobInstance?,
  us2 : @pretyping.GlobInstance?,
) -> Bool {
  nops_compare_glob_universe_instances(true, Ref(false), us1, us2)
}

///|
/// Errors of [compare_notation_constr]: [Exit] and the
/// [Invalid_argument] / [Option.Heterogeneous] of the list/array/option
/// iterators on arguments of different shapes.
priv suberror NopsCmpError {
  NopsExit
  NopsInvalid
  /// [Failure "hd"] of [List.hd !tail], not caught by
  /// [compare_notation_constr]: re-raised as [Failure("hd")].
  NopsHd
}

///|
fn[A, B] nops_cmp_iter2(
  f : (A, B) -> Unit raise NopsCmpError,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> Unit raise NopsCmpError {
  match (l1, l2) {
    (Empty, Empty) => ()
    (More(a, tail=r1), More(b, tail=r2)) => {
      f(a, b)
      nops_cmp_iter2(f, r1, r2)
    }
    _ => raise NopsInvalid
  }
}

///|
fn[A, B, C] nops_cmp_fold_left2(
  f : (A, B, C) -> A raise NopsCmpError,
  acc : A,
  l1 : @list.List[B],
  l2 : @list.List[C],
) -> A raise NopsCmpError {
  match (l1, l2) {
    (Empty, Empty) => acc
    (More(a, tail=r1), More(b, tail=r2)) =>
      nops_cmp_fold_left2(f, f(acc, a, b), r1, r2)
    _ => raise NopsInvalid
  }
}

///|
fn[A, B] nops_cmp_opt_iter2(
  f : (A, B) -> Unit raise NopsCmpError,
  o1 : A?,
  o2 : B?,
) -> Unit raise NopsCmpError {
  match (o1, o2) {
    (None, None) => ()
    (Some(a), Some(b)) => f(a, b)
    _ => raise NopsInvalid
  }
}

///|
fn[A, B, C] nops_cmp_opt_fold_left2(
  f : (A, B, C) -> A raise NopsCmpError,
  acc : A,
  o1 : B?,
  o2 : C?,
) -> A raise NopsCmpError {
  match (o1, o2) {
    (None, None) => acc
    (Some(a), Some(b)) => f(acc, a, b)
    _ => raise NopsInvalid
  }
}

///|
/// [compare_notation_constr lt var_eq_hole (vars1,vars2) t1 t2]: when [lt]
/// is [true], tell if [t1] is a strict refinement of [t2] (this is a
/// partial order, so returning [false] does not mean that [t2] is finer
/// than [t1]); when [lt] is false, tell if [t1] is the same pattern as
/// [t2].
fn nops_compare_notation_constr(
  lt : Bool,
  var_eq_hole : Bool,
  vars : (@list.List[String], @list.List[String]),
  t1 : NotationConstr,
  t2 : NotationConstr,
) -> Bool raise {
  // this is used to reason up to order of notation variables
  let alphameta : Ref[@list.List[(String, String)]] = Ref(@list.List([]))
  // this becomes true when at least one subterm is detected as strictly
  // smaller
  let strictly_lt = Ref(false)
  // this is the stack of inner of iter patterns for comparison with a new
  // iteration or the tail of a recursive pattern
  let tail_stack : Ref[@list.List[NotationConstr]] = Ref(@list.List([]))
  let check_alphameta = (id1 : String, id2 : String) => {
    match alphameta.val.lookup(id1) {
      Some(id) => if id != id2 { raise NopsExit }
      None => alphameta.val = alphameta.val.prepend((id1, id2))
    }
  }
  let check_eq_id = (
    vars : (@list.List[String], @list.List[String]),
    renaming : @list.List[(@kernel.Name, String)],
    id1 : String,
    id2 : String,
  ) => {
    let ismeta1 = vars.0.contains(id1)
    let ismeta2 = vars.1.contains(id2)
    match (ismeta1, ismeta2) {
      (true, true) => check_alphameta(id1, id2)
      (false, false) =>
        if !nops_alpha_var(id1, id2, renaming) {
          raise NopsExit
        }
      (false, true) =>
        if !lt {
          raise NopsExit
        } else {
          // a binder which is not bound in the notation can be considered
          // as strictly more precise since it prevents the notation
          // variables in its scope to be bound by this binder
          strictly_lt.val = true
        }
      (true, false) => if !lt { raise NopsExit }
    }
  }
  let check_eq_name = (
    vars : (@list.List[String], @list.List[String]),
    renaming : @list.List[(@kernel.Name, String)],
    na1 : @kernel.Name,
    na2 : @kernel.Name,
  ) => {
    match (na1, na2) {
      (Name(id1), Name(id2)) => {
        check_eq_id(vars, renaming, id1, id2)
        renaming.prepend((Name(id1), id2))
      }
      (Anonymous, Anonymous) => renaming
      (Anonymous, Name(_)) if lt => renaming
      _ => raise NopsExit
    }
  }
  fn aux(
    vars : (@list.List[String], @list.List[String]),
    renaming : @list.List[(@kernel.Name, String)],
    t1 : NotationConstr,
    t2 : NotationConstr,
  ) -> Unit raise NopsCmpError {
    let (vars1, vars2) = vars
    match (t1, t2) {
      (NVar(id1), NVar(id2)) if id1 == ldots_var && id2 == ldots_var => ()
      (_, NVar(id2)) if lt && id2 == ldots_var =>
        tail_stack.val = tail_stack.val.prepend(t1)
      (NVar(id1), _) if lt && id1 == ldots_var =>
        tail_stack.val = tail_stack.val.prepend(t2)
      (NVar(id1), NVar(id2)) => check_eq_id(vars, renaming, id1, id2)
      (NHole(_), NVar(id2)) if lt && vars2.contains(id2) => ()
      (NVar(id1), NHole(_)) if lt && vars1.contains(id1) => ()
      (_, NVar(id2)) if lt && vars2.contains(id2) => strictly_lt.val = true
      (NRef(gr1, u1), NRef(gr2, u2)) if gr1 == gr2 &&
        nops_compare_glob_universe_instances(lt, strictly_lt, u1, u2) => ()
      (NHole(_), NHole(_)) => () // FIXME?
      (_, NHole(_)) if lt => strictly_lt.val = true
      (NGenarg(_), NGenarg(_)) => () // FIXME?
      (NList(i1, j1, iter1, tail1, b1), NList(i2, j2, iter2, tail2, b2))
      | (
        NBinderList(i1, j1, iter1, tail1, b1),
        NBinderList(i2, j2, iter2, tail2, b2),
      ) => {
        if b1 != b2 {
          raise NopsExit
        }
        let vars1 = nops_replace_var(i1, j1, vars1)
        let vars2 = nops_replace_var(i2, j2, vars2)
        check_alphameta(i1, i2)
        aux((vars1, vars2), renaming, iter1, iter2)
        aux(vars, renaming, tail1, tail2)
      }
      (NBinderList(i1, j1, iter1, tail1, _), NList(i2, j2, iter2, tail2, _))
      | (NList(i1, j1, iter1, tail1, _), NBinderList(i2, j2, iter2, tail2, _)) => {
        // They may overlap on a unique iteration of them
        let vars1 = nops_replace_var(i1, j1, vars1)
        let vars2 = nops_replace_var(i2, j2, vars2)
        aux((vars1, vars2), renaming, iter1, iter2)
        aux(vars, renaming, tail1, tail2)
      }
      (t1, NList(i2, j2, iter2, tail2, _))
      | (t1, NBinderList(i2, j2, iter2, tail2, _)) if lt => {
        // checking if t1 is a finite iteration of the pattern
        let vars2 = nops_replace_var(i2, j2, vars2)
        aux((vars1, vars2), renaming, t1, iter2)
        let t1 = match tail_stack.val {
          More(t, tail=rest) => {
            tail_stack.val = rest
            t
          }
          Empty => raise NopsHd
        }
        // either matching a new iteration, or matching the tail
        aux(vars, renaming, t1, tail2) catch {
          NopsExit => aux(vars, renaming, t1, t2)
          e => raise e
        }
      }
      (NList(i1, j1, iter1, tail1, _), t2)
      | (NBinderList(i1, j1, iter1, tail1, _), t2) if lt => {
        // we see the NList as a single iteration
        let vars1 = nops_replace_var(i1, j1, vars1)
        aux((vars1, vars2), renaming, iter1, t2)
        let t2 = match tail_stack.val {
          More(t, tail=rest) => {
            tail_stack.val = rest
            t
          }
          // ".." is in a discarded fine-grained position
          Empty => raise NopsExit
        }
        // it had to be a single iteration of iter1
        aux(vars, renaming, tail1, t2)
      }
      (NApp(t1, a1), NApp(t2, a2)) => {
        aux(vars, renaming, t1, t2)
        nops_cmp_iter2((x, y) => aux(vars, renaming, x, y), a1, a2)
      }
      (NProj((cst1, u1), l1, a1), NProj((cst2, u2), l2, a2)) if cst1 == cst2 &&
        nops_compare_glob_universe_instances(lt, strictly_lt, u1, u2) => {
        nops_cmp_iter2((x, y) => aux(vars, renaming, x, y), l1, l2)
        aux(vars, renaming, a1, a2)
      }
      (NLambda(na1, t1, u1), NLambda(na2, t2, u2))
      | (NProd(na1, t1, u1), NProd(na2, t2, u2)) => {
        match (t1, t2) {
          (None, None) => ()
          (Some(_), None) => if lt { strictly_lt.val = true }
          (Some(t1), Some(t2)) => aux(vars, renaming, t1, t2)
          (None, Some(_)) => raise NopsExit
        }
        let renaming = check_eq_name(vars, renaming, na1, na2)
        aux(vars, renaming, u1, u2)
      }
      (NLetIn(na1, b1, t1, u1), NLetIn(na2, b2, t2, u2)) => {
        aux(vars, renaming, b1, b2)
        // TODO : subtyping?
        nops_cmp_opt_iter2((x, y) => aux(vars, renaming, x, y), t1, t2)
        let renaming = check_eq_name(vars, renaming, na1, na2)
        aux(vars, renaming, u1, u2)
      }
      (NCases(_, o1, r1, p1), NCases(_, o2, r2, p2)) => {
        // FIXME?
        let check_pat = (
          x1 : (@list.List[@pretyping.CasesPattern], NotationConstr),
          x2 : (@list.List[@pretyping.CasesPattern], NotationConstr),
        ) => {
          let (p1, t1) = x1
          let (p2, t2) = x2
          // TODO: subtyping and renaming
          if !nops_for_all2eq(@pretyping.cases_pattern_eq, p1, p2) {
            raise NopsExit
          }
          aux(vars, renaming, t1, t2)
        }
        let eqf = (
          renaming : @list.List[(@kernel.Name, String)],
          x1 : (
            NotationConstr,
            (@kernel.Name, (@kernel.Inductive, @list.List[@kernel.Name])?),
          ),
          x2 : (
            NotationConstr,
            (@kernel.Name, (@kernel.Inductive, @list.List[@kernel.Name])?),
          ),
        ) => {
          let (t1, (na1, o1)) = x1
          let (t2, (na2, o2)) = x2
          aux(vars, renaming, t1, t2)
          let renaming = check_eq_name(vars, renaming, na1, na2)
          let eq = (
            renaming : @list.List[(@kernel.Name, String)],
            y1 : (@kernel.Inductive, @list.List[@kernel.Name]),
            y2 : (@kernel.Inductive, @list.List[@kernel.Name]),
          ) => {
            if y1.0 != y2.0 {
              raise NopsExit
            }
            nops_cmp_fold_left2(
              (r, a, b) => check_eq_name(vars, r, a, b),
              renaming,
              y1.1,
              y2.1,
            )
          }
          nops_cmp_opt_fold_left2(eq, renaming, o1, o2)
        }
        let renaming = nops_cmp_fold_left2(eqf, renaming, r1, r2)
        nops_cmp_opt_iter2((x, y) => aux(vars, renaming, x, y), o1, o2)
        nops_cmp_iter2(check_pat, p1, p2)
      }
      (NLetTuple(nas1, (na1, o1), t1, u1), NLetTuple(nas2, (na2, o2), t2, u2)) => {
        aux(vars, renaming, t1, t2)
        let renaming = check_eq_name(vars, renaming, na1, na2)
        nops_cmp_opt_iter2((x, y) => aux(vars, renaming, x, y), o1, o2)
        let renaming2 = nops_cmp_fold_left2(
          (r, a, b) => check_eq_name(vars, r, a, b),
          renaming,
          nas1,
          nas2,
        )
        aux(vars, renaming2, u1, u2)
      }
      (NIf(t1, (na1, o1), u1, r1), NIf(t2, (na2, o2), u2, r2)) => {
        aux(vars, renaming, t1, t2)
        aux(vars, renaming, u1, u2)
        aux(vars, renaming, r1, r2)
        let renaming = check_eq_name(vars, renaming, na1, na2)
        nops_cmp_opt_iter2((x, y) => aux(vars, renaming, x, y), o1, o2)
      }
      (NRec(_, ids1, ts1, us1, rs1), NRec(_, ids2, ts2, us2, rs2)) => {
        // FIXME?
        let eq = (
          renaming : @list.List[(@kernel.Name, String)],
          x1 : (@kernel.Name, NotationConstr?, NotationConstr),
          x2 : (@kernel.Name, NotationConstr?, NotationConstr),
        ) => {
          let (na1, o1, t1) = x1
          let (na2, o2, t2) = x2
          nops_cmp_opt_iter2((x, y) => aux(vars, renaming, x, y), o1, o2)
          aux(vars, renaming, t1, t2)
          check_eq_name(vars, renaming, na1, na2)
        }
        if ids1.length() != ids2.length() {
          raise NopsInvalid
        }
        let mut renaming = renaming
        for i in 0..<ids1.length() {
          check_eq_id(vars, renaming, ids1[i], ids2[i])
          renaming = renaming.prepend((Name(ids1[i]), ids2[i]))
        }
        if ts1.length() != ts2.length() {
          raise NopsInvalid
        }
        let renamings = []
        for i in 0..<ts1.length() {
          renamings.push(nops_cmp_fold_left2(eq, renaming, ts1[i], ts2[i]))
        }
        if renamings.length() != us1.length() ||
          renamings.length() != us2.length() {
          raise NopsInvalid
        }
        for i in 0..<us1.length() {
          aux(vars, renamings[i], us1[i], us2[i])
        }
        let renamings2 = renamings.map(r => renaming.concat(r))
        if renamings2.length() != rs1.length() ||
          renamings2.length() != rs2.length() {
          raise NopsInvalid
        }
        for i in 0..<rs1.length() {
          aux(vars, renamings2[i], rs1[i], rs2[i])
        }
      }
      (NSort(s1), NSort(s2)) if @pretyping.glob_sort_eq(s1, s2) => ()
      (NCast(c1, k1, t1), NCast(c2, k2, t2)) => {
        aux(vars, renaming, c1, c2)
        let keq = match (k1, k2) {
          (None, None) => true
          (Some(a), Some(b)) => @pretyping.cast_kind_eq(a, b)
          _ => false
        }
        if !keq {
          raise NopsExit
        }
        aux(vars, renaming, t1, t2)
      }
      (NInt(i1), NInt(i2)) if i1 == i2 => ()
      (NFloat(f1), NFloat(f2)) if @kernel.float64_equal(f1, f2) => ()
      (NArray(t1, def1, ty1), NArray(t2, def2, ty2)) => {
        if t1.length() != t2.length() {
          raise NopsInvalid
        }
        for i in 0..<t1.length() {
          aux(vars, renaming, t1[i], t2[i])
        }
        aux(vars, renaming, def1, def2)
        aux(vars, renaming, ty1, ty2)
      }
      _ => raise NopsExit
    }
  }

  try {
    aux(vars, @list.List([]), t1, t2)
    if !lt {
      // Check that order of notation metavariables does not matter
      nops_cmp_iter2(check_alphameta, vars.0, vars.1)
    }
    !lt || var_eq_hole || strictly_lt.val
  } catch {
    NopsExit | NopsInvalid => false
    NopsHd => raise Failure("hd")
  }
}

///|
/// [eq_notation_constr]
pub fn eq_notation_constr(
  vars : (@list.List[String], @list.List[String]),
  t1 : NotationConstr,
  t2 : NotationConstr,
) -> Bool {
  physical_equal(t1, t2) ||
  // [Failure "hd"] is only raised when [lt] is true
  (nops_compare_notation_constr(false, false, vars, t1, t2) catch {
    _ => abort("unreachable")
  })
}

///|
/// [strictly_finer_notation_constr]: tell if [t1] is a strict refinement
/// of [t2] ("strictly finer" is the order generated by constructed-node <=
/// var/hole).
pub fn strictly_finer_notation_constr(
  vars : (@list.List[String], @list.List[String]),
  t1 : NotationConstr,
  t2 : NotationConstr,
) -> Bool raise {
  nops_compare_notation_constr(true, false, vars, t1, t2)
}

///|
/// [finer_notation_constr]: "finer" is the order also including var = hole
/// and hole = var.
fn nops_finer_notation_constr(
  vars : (@list.List[String], @list.List[String]),
  t1 : NotationConstr,
  t2 : NotationConstr,
) -> Bool raise {
  nops_compare_notation_constr(true, true, vars, t1, t2)
}

///|
fn nops_adjust_application(
  c1 : NotationConstr,
  c2 : NotationConstr,
) -> NotationConstr {
  match (c1, c2) {
    (NApp(t1, a1), NList(_, _, NApp(_, a2), _, _))
    | (NApp(t1, a1), NBinderList(_, _, NApp(_, a2), _, _))
    | (NApp(t1, a1), NApp(_, a2)) if a1.length() >= a2.length() =>
      NApp(t1, a1.take(a2.length()))
    (NApp(t1, _), _) => t1
    _ => c1
  }
}

///|
/// [strictly_finer_interpretation_than]: tell if a notation interpretation
/// is strictly included in another one.
pub fn strictly_finer_interpretation_than(
  i1 : Interpretation,
  i2 : Interpretation,
) -> Bool raise {
  let (vars1, c1) = i1
  let (vars2, c2) = i2
  let c1 = nops_adjust_application(c1, c2)
  strictly_finer_notation_constr(
    (vars1.map(p => p.0), vars2.map(p => p.0)),
    c1,
    c2,
  )
}

///|
/// [finer_interpretation_than]: tell if a notation interpretation is
/// included in another one.
pub fn[A, B] finer_interpretation_than(
  i1 : InterpretationGen[A],
  i2 : InterpretationGen[B],
) -> Bool raise {
  let (vars1, c1) = i1
  let (vars2, c2) = i2
  let c1 = nops_adjust_application(c1, c2)
  nops_finer_notation_constr((vars1.map(p => p.0), vars2.map(p => p.0)), c1, c2)
}

// ---------------------------------------------------------------------------
// Re-interpret a notation as a glob_constr, taking care of binders

///|
fn nops_name_to_ident(na : @kernel.Name) -> String raise @lib.UserError {
  match na {
    Anonymous =>
      @lib.user_err(@lib.str("This expression should be a simple identifier."))
    Name(id) => id
  }
}

///|
fn nops_product_of_cases_patterns(
  patl : @list.List[@list.List[@pretyping.CasesPattern]],
) -> @list.List[@list.List[@pretyping.CasesPattern]] {
  patl
  .rev()
  .fold(init=@list.List([@list.List([])]), (restl, patl) => {
    patl.flat_map(p => restl.map(rest => rest.prepend(p)))
  })
}

///|
fn[E] nops_cases_pattern_fold_map(
  loc : @lib.Loc?,
  g : (E, @kernel.Name) -> (
    E,
    ((@list.List[String], @list.List[@pretyping.CasesPattern]), String)?,
    @kernel.Name,
  ) raise,
  e : E,
  pat : @pretyping.CasesPattern,
) -> (E, @list.List[@pretyping.CasesPattern]) raise {
  match pat.get() {
    PatVar(na) => {
      let (e2, disjpat, na2) = g(e, na)
      (
        e2,
        match disjpat {
          None => @list.List([@lib.DAst::make(PatVar(na2), loc?)])
          Some(((_, disjpat), _)) => disjpat
        },
      )
    }
    PatCstr(cstr, patl, na) => {
      // the environment returned by [g] on the alias is discarded, as in
      // OCaml (the subpatterns are folded from the original [e])
      let (_, disjpat, na2) = g(e, na)
      if disjpat is Some(_) {
        @lib.user_err(
          @lib.str("Unable to instantiate an \"as\" clause with a pattern."),
        )
      }
      let (e2, patl2) = nops_fold_left_map(
        (e, p) => nops_cases_pattern_fold_map(loc, g, e, p),
        e,
        patl,
      )
      // Distribute outwards the inner disjunctive patterns
      let disjpatl2 = nops_product_of_cases_patterns(patl2)
      (
        e2,
        disjpatl2.map(patl2 => {
          @lib.DAst::make(@pretyping.PatCstr(cstr, patl2, na2), loc?)
        }),
      )
    }
  }
}

///|
/// [List.fold_left_map]
fn[E, A, B] nops_fold_left_map(
  f : (E, A) -> (E, B) raise?,
  e : E,
  l : @list.List[A],
) -> (E, @list.List[B]) raise? {
  let acc = []
  let mut e = e
  for x in l {
    let (e2, y) = f(e, x)
    e = e2
    acc.push(y)
  }
  (e, @list.List(acc))
}

///|
fn nops_subst_binder_type_vars(
  l : @list.List[(String, @pretyping.GlobConstr)],
  k : @engine.GlobEvarKind,
) -> @engine.GlobEvarKind {
  match k {
    GBinderType(Name(id)) => {
      let id = match l.lookup(id) {
        Some(c) =>
          match c.get() {
            GVar(id2) => id2
            _ => id
          }
        None => id
      }
      GBinderType(Name(id))
    }
    e => e
  }
}

///|
fn nops_subst_glob_vars(
  l : @list.List[(String, @pretyping.GlobConstr)],
  gc : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  gc.map(x => {
    match x {
      GVar(id) =>
        match l.lookup(id) {
          Some(c) => c.get()
          None => x
        }
      GHole(k) => GHole(nops_subst_binder_type_vars(l, k))
      _ => {
        let g = (na : @kernel.Name) => {
          match na {
            Name(id) =>
              @kernel.Name::Name(
                match l.lookup(id) {
                  Some(c) =>
                    match c.get() {
                      GVar(id2) => id2
                      _ => id
                    }
                  None => id
                },
              )
            Anonymous => na
          }
        }
        // assume: id is not binding
        // [g] maps a [Name] to a [Name]: [Name.get_id] cannot fail
        @pretyping.map_glob_constr_left_to_right_with_names(
          c => nops_subst_glob_vars(l, c),
          g,
          gc,
        ).get() catch {
          _ => abort("unreachable")
        }
      }
    }
  })
}

///|
/// [binder_status_fun]
pub(all) struct BinderStatusFun[A] {
  no : (A) -> A
  restart_prod : (A) -> A
  restart_lambda : (A) -> A
  switch_prod : (A) -> A
  switch_lambda : (A) -> A
  slide : (A) -> A
}

///|
fn[A] nops_default_binder_status_fun() -> BinderStatusFun[A] {
  {
    no: x => x,
    restart_prod: x => x,
    restart_lambda: x => x,
    switch_prod: x => x,
    switch_lambda: x => x,
    slide: x => x,
  }
}

///|
fn nops_test_implicit_argument_mark(
  bk : @pretyping.BindingKind,
) -> Unit raise @lib.UserError {
  if !@pretyping.binding_kind_eq(bk, Explicit) {
    @lib.user_err(@lib.str("Unexpected implicit argument mark."))
  }
}

///|
fn nops_test_pattern_cast(
  t : @pretyping.GlobConstr?,
) -> Unit raise @lib.UserError {
  match t {
    None => ()
    Some(t) => @lib.user_err(@lib.str("Unsupported pattern cast."), loc?=t.loc)
  }
}

///|
/// The binder function [g] of [glob_constr_of_notation_constr_with_binders].
pub type NotationBinderFun[A] = (A, @kernel.Name, @pretyping.GlobConstr?) -> (
  A,
  ((@list.List[String], @list.List[@pretyping.CasesPattern]), String)?,
  @kernel.Name,
  @pretyping.BindingKind,
  @pretyping.GlobConstr?,
) raise

///|
fn[A] nops_protect(
  g : NotationBinderFun[A],
  e : A,
  na : @kernel.Name,
) -> (A, @kernel.Name) raise {
  let (e2, disjpat, na, bk, t) = g(e, na, None)
  if disjpat is Some(_) {
    @lib.user_err(@lib.str("Unsupported substitution of an arbitrary pattern."))
  }
  nops_test_implicit_argument_mark(bk)
  nops_test_pattern_cast(t)
  (e2, na)
}

///|
fn nops_set_anonymous_type(
  na : @kernel.Name,
  t : @pretyping.GlobConstr?,
) -> @pretyping.GlobConstr {
  match t {
    None => @lib.DAst::make(@pretyping.GHole(GBinderType(na)))
    Some(t) => t
  }
}

///|
fn nops_apply_cases_pattern_term(
  loc : @lib.Loc?,
  ids_disjpat : (@list.List[String], @list.List[@pretyping.CasesPattern]),
  tm : @pretyping.GlobConstr,
  c : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  let (ids, disjpat) = ids_disjpat
  let eqns = disjpat.map(pat => {
    @lib.CAst::make((ids, @list.List([pat]), c), loc?)
  })
  @lib.DAst::make(
    @pretyping.GCases(
      LetPatternStyle,
      None,
      @list.List([(tm, (Anonymous, None))]),
      eqns,
    ),
    loc?,
  )
}

///|
/// [apply_cases_pattern ?loc ((ids,disjpat),id) c]
pub fn apply_cases_pattern(
  loc? : @lib.Loc,
  ids_disjpat_id : (
    (@list.List[String], @list.List[@pretyping.CasesPattern]),
    String,
  ),
  c : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  let (ids_disjpat, id) = ids_disjpat_id
  nops_apply_cases_pattern_term(
    loc,
    ids_disjpat,
    @lib.DAst::make(@pretyping.GVar(id), loc?),
    c,
  )
}

///|
/// [glob_constr_of_notation_constr_with_binders ?loc g f ?h e nc]:
/// re-interpret a notation as a [glob_constr], taking care of binders.
pub fn[A] glob_constr_of_notation_constr_with_binders(
  loc? : @lib.Loc,
  g : NotationBinderFun[A],
  f : (A, NotationConstr) -> @pretyping.GlobConstr raise,
  h? : BinderStatusFun[A],
  e : A,
  nc : NotationConstr,
) -> @pretyping.GlobConstr raise {
  let h = match h {
    Some(h) => h
    None => nops_default_binder_status_fun()
  }
  let lt = (x : @pretyping.GlobConstrR) => @lib.DAst::make(x, loc?)
  let r : @pretyping.GlobConstrR = match nc {
    NVar(id) => GVar(id)
    NApp(a, args) => {
      let e = (h.no)(e)
      // OCaml evaluates [mkGApp (f e a) (List.map (f e) args)] right to
      // left: the arguments, then the head.
      let fargs = args.map(x => f(e, x))
      @pretyping.mk_gapp(f(e, a), fargs).get()
    }
    NProj(p, args, c) => {
      let e = (h.no)(e)
      let fc = f(e, c)
      GProj(p, args.map(x => f(e, x)), fc)
    }
    NList(x, y, iter, tail, swap) | NBinderList(x, y, iter, tail, swap) => {
      let t = f(e, tail)
      let it = f(e, iter)
      let innerl = if swap {
        @list.List([(ldots_var, t), (y, lt(GVar(x)))])
      } else {
        @list.List([(ldots_var, t)])
      }
      let inner = lt(
        GApp(
          lt(GVar(ldots_var)),
          @list.List([nops_subst_glob_vars(innerl, it)]),
        ),
      )
      let outerl = if swap {
        @list.List([(ldots_var, inner)])
      } else {
        @list.List([(ldots_var, inner), (y, lt(GVar(x)))])
      }
      nops_subst_glob_vars(outerl, it).get()
    }
    NLambda(na, ty, c) => {
      let e = (h.switch_lambda)(e)
      let ty = match ty {
        None => None
        Some(t) => Some(f((h.restart_prod)(e), t))
      }
      let (e2, disjpat, na2, bk, ty) = g(e, na, ty)
      let body = f(e2, c)
      let body = match disjpat {
        None => body
        Some(d) => apply_cases_pattern(loc?, d, body)
      }
      GLambda(na2, None, bk, nops_set_anonymous_type(na, ty), body)
    }
    NProd(na, ty, c) => {
      let e = (h.switch_prod)(e)
      let ty = match ty {
        None => None
        Some(t) => Some(f((h.restart_prod)(e), t))
      }
      let (e2, disjpat, na2, bk, ty) = g(e, na, ty)
      let body = f(e2, c)
      let body = match disjpat {
        None => body
        Some(d) => apply_cases_pattern(loc?, d, body)
      }
      GProd(na2, None, bk, nops_set_anonymous_type(na, ty), body)
    }
    NLetIn(na, b, t, c) => {
      let t = match t {
        None => None
        Some(t) => Some(f((h.restart_prod)(e), t))
      }
      let (e2, disjpat, na, bk, t) = g(e, na, t)
      nops_test_implicit_argument_mark(bk)
      match disjpat {
        None => {
          let fc = f(e2, c)
          GLetIn(na, None, f((h.restart_lambda)(e), b), t, fc)
        }
        Some((disjpat, _id)) => {
          nops_test_pattern_cast(t)
          let fc = f(e2, c)
          nops_apply_cases_pattern_term(loc, disjpat, f(e, b), fc).get()
        }
      }
    }
    NCases(sty, rtntypopt, tml, eqnl) => {
      let e = (h.no)(e)
      let mut e2 = e
      let mut tml2 : @list.List[@pretyping.TomatchTuple] = @list.List([])
      for item in tml.rev() {
        let (tm, (na, t)) = item
        let t2 = match t {
          None => None
          Some((ind, nal)) => {
            let mut nal2 : @list.List[@kernel.Name] = @list.List([])
            for na in nal.rev() {
              let (e3, na3) = nops_protect(g, e2, na)
              e2 = e3
              nal2 = nal2.prepend(na3)
            }
            Some(@lib.CAst::make((ind, nal2), loc?))
          }
        }
        let (e3, na2) = nops_protect(g, e2, na)
        e2 = e3
        tml2 = tml2.prepend((f(e, tm), (na2, t2)))
      }
      let fold = (acc : (@list.List[String], A), na : @kernel.Name) => {
        let (idl, e) = acc
        let (e, disjpat, na, bk, t) = g(e, na, None)
        nops_test_implicit_argument_mark(bk)
        nops_test_pattern_cast(t)
        let idl = match na {
          Name(id) => idl.prepend(id)
          Anonymous => idl
        }
        ((idl, e), disjpat, na)
      }
      let eqnl2 = eqnl.map(eqn => {
        let (patl, rhs) = eqn
        let ((idl, e), patl) = nops_fold_left_map(
          (acc, p) => nops_cases_pattern_fold_map(loc, fold, acc, p),
          (@list.List([]), e),
          patl,
        )
        let disjpatl = nops_product_of_cases_patterns(patl)
        disjpatl.map(patl => @lib.CAst::make((idl, patl, f(e, rhs))))
      })
      GCases(
        sty,
        match rtntypopt {
          None => None
          Some(r) => Some(f(e2, r))
        },
        tml2,
        eqnl2.flatten(),
      )
    }
    NLetTuple(nal, (na, po), b, c) => {
      let e = (h.no)(e)
      let (e2, nal) = nops_fold_left_map(
        (e, na) => nops_protect(g, e, na),
        e,
        nal,
      )
      let (e3, na) = nops_protect(g, e, na)
      let fc = f(e2, c)
      let fb = f(e, b)
      GLetTuple(
        nal,
        (
          na,
          match po {
            None => None
            Some(p) => Some(f(e3, p))
          },
        ),
        fb,
        fc,
      )
    }
    NIf(c, (na, po), b1, b2) => {
      let e = (h.no)(e)
      let (e2, na) = nops_protect(g, e, na)
      let fb2 = f(e, b2)
      let fb1 = f(e, b1)
      let fpo = match po {
        None => None
        Some(p) => Some(f(e2, p))
      }
      GIf(f(e, c), (na, fpo), fb1, fb2)
    }
    NRec(fk, idl, dll, tl, bl) => {
      let mut e = (h.no)(e)
      let dll2 = []
      for dl in dll {
        let (e3, dl2) = nops_fold_left_map(
          (e, d : (@kernel.Name, NotationConstr?, NotationConstr)) => {
            let (na, oc, b) = d
            let (e, na) = nops_protect(g, e, na)
            let fb = f(e, b)
            let decl : @pretyping.GlobDecl = (
              na,
              None,
              Explicit,
              match oc {
                None => None
                Some(c) => Some(f(e, c))
              },
              fb,
            )
            (e, decl)
          },
          e,
          dl,
        )
        e = e3
        dll2.push(dl2)
      }
      let mut e2 = e
      let idl2 = []
      for id in idl {
        let (e3, na) = nops_protect(g, e2, Name(id))
        e2 = e3
        idl2.push(nops_name_to_ident(na))
      }
      let fbl = bl.map(x => f(e2, x))
      GRec(fk, idl2, dll2, tl.map(x => f(e, x)), fbl)
    }
    NCast(c, k, t) => {
      let ft = f((h.slide)(e), t)
      GCast(f(e, c), k, ft)
    }
    NSort(x) => GSort(x)
    NHole(x) => GHole(x)
    NGenarg(arg) => GGenarg(arg)
    NRef(x, u) => GRef(x, u)
    NInt(i) => GInt(i)
    NFloat(f) => GFloat(f)
    NString(s) => GString(s)
    NArray(t, def, ty) => {
      let fty = f(e, ty)
      let fdef = f(e, def)
      GArray(None, t.map(x => f(e, x)), fdef, fty)
    }
  }
  lt(r)
}

///|
fn nops_glob_constr_of_notation_constr_aux(
  loc : @lib.Loc?,
  x : NotationConstr,
) -> @pretyping.GlobConstr raise {
  glob_constr_of_notation_constr_with_binders(
    loc?,
    (_u : Unit, id, t) => ((), None, id, Explicit, t),
    (_u, x) => nops_glob_constr_of_notation_constr_aux(loc, x),
    (),
    x,
  )
}

///|
/// [glob_constr_of_notation_constr ?loc x]
pub fn glob_constr_of_notation_constr(
  loc? : @lib.Loc,
  x : NotationConstr,
) -> @pretyping.GlobConstr {
  // The binder function is the identity: no error can be raised.
  nops_glob_constr_of_notation_constr_aux(loc, x) catch {
    e =>
      abort(
        "Anomaly: glob_constr_of_notation_constr: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// [pr_notation_info prglob ntn c]
pub fn pr_notation_info(
  prglob : (@pretyping.GlobConstr) -> @lib.Pp raise?,
  ntn : String,
  c : NotationConstr,
) -> @lib.Pp raise? {
  @lib.str(@clib.CString::quote_coq_string(ntn)) +
  @lib.str(" :=") +
  @lib.spc() +
  prglob(glob_constr_of_notation_constr(c))
}
