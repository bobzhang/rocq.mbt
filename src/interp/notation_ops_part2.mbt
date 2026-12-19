// Port of interp/notation_ops.ml (part 2): translating a glob_constr into a
// notation, interpreting recursive patterns; substitution of kernel names.
//
// Deviations: see notation_ops.mbt. In addition:
// * The mutually recursive local functions [aux] / [aux'] of
//   [notation_constr_and_vars_of_glob_constr] are the top-level
//   [nops_ntn_aux] / [nops_ntn_aux2] sharing a [NopsNtnCtx] record holding
//   the [found] / [forgetful] references.
// * [subst_notation_constr] is non-raising (library substitution functions
//   are non-raising): the re-interpretation of a substituted reference as
//   a term ([notation_constr_of_constr], which cannot fail on a detyped
//   closed term) aborts on an error. [assert (t = None)] is an [abort].
// * Physical equality ([==]) of the smart maps is [physical_equal].

///|
/// [found_variables]
priv struct NopsFoundVariables {
  vars : @list.List[String]
  recursive_term_vars : @list.List[(String, String)]
  recursive_binders_vars : @list.List[(String, String)]
}

///|
fn nops_add_id(r : Ref[NopsFoundVariables], id : String) -> Unit {
  r.val = { ..r.val, vars: r.val.vars.prepend(id), }
}

///|
fn nops_add_name(r : Ref[NopsFoundVariables], na : @kernel.Name) -> Unit {
  match na {
    Anonymous => ()
    Name(id) => nops_add_id(r, id)
  }
}

///|
/// [mkNApp1]: ensure flattening of nested applicative nodes.
fn nops_mk_napp1(g : NotationConstr, a : NotationConstr) -> NotationConstr {
  match g {
    NApp(g, args) => NApp(g, args.concat(@list.List([a])))
    _ => NApp(g, @list.List([a]))
  }
}

///|
fn nops_is_gvar(id : String, c : @pretyping.GlobConstr) -> Bool {
  match c.get() {
    GVar(id2) => id == id2
    _ => false
  }
}

///|
/// [Not_found] of [split_at_recursive_part] / [compare_recursive_parts].
priv suberror NopsNotFound

///|
fn nops_split_at_recursive_part(
  c : @pretyping.GlobConstr,
) -> (@pretyping.GlobConstr, @pretyping.GlobConstr) raise NopsNotFound {
  let sub : Ref[@pretyping.GlobConstr?] = Ref(None)
  fn aux(
    c : @pretyping.GlobConstr,
  ) -> @pretyping.GlobConstr raise NopsNotFound {
    let loc0 = c.loc
    match c.get() {
      GApp(f, More(c, tail=l)) if nops_is_gvar(ldots_var, f) => {
        let loc = f.loc
        match sub.val {
          None => {
            sub.val = Some(c)
            match l {
              Empty => @lib.DAst::make(@pretyping.GVar(ldots_var), loc?)
              _ =>
                @lib.DAst::make(
                  @pretyping.GApp(
                    @lib.DAst::make(@pretyping.GVar(ldots_var), loc?),
                    l,
                  ),
                  loc?=loc0,
                )
            }
          }
          // Not narrowed enough to find only one recursive part
          Some(_) => raise NopsNotFound
        }
      }
      _ => @pretyping.map_glob_constr(x => aux(x), c)
    }
  }

  let outer_iterator = aux(c)
  match sub.val {
    // No recursive pattern found
    None => raise NopsNotFound
    Some(c) =>
      match outer_iterator.get() {
        // Not enough context
        GVar(v) if v == ldots_var => raise NopsNotFound
        _ => (outer_iterator, c)
      }
  }
}

///|
fn nops_subtract_loc(loc1 : @lib.Loc?, loc2 : @lib.Loc?) -> @lib.Loc? {
  let l1 = match loc1 {
    None => 0
    Some(l) => l.unloc().0
  }
  let l2 = match loc2 {
    None => 0
    Some(l) => l.unloc().0
  }
  Some(@lib.Loc::make_loc(l1, l2 - 1))
}

///|
fn nops_check_is_hole(
  id : String,
  t : @pretyping.GlobConstr?,
) -> Unit raise @lib.UserError {
  match t {
    None => ()
    Some(t) =>
      match t.get() {
        GHole(_) => ()
        _ =>
          @lib.user_err(
            @lib.strbrk("In recursive notation with binders, ") +
            @lib.str(id) +
            @lib.strbrk(" is expected to come without type."),
            loc?=@pretyping.loc_of_glob_constr(t),
          )
      }
  }
}

///|
fn nops_check_pair_matching(
  loc : @lib.Loc?,
  x : String,
  y : String,
  x2 : String,
  y2 : String,
  revert : Bool,
  revert2 : Bool,
) -> Unit raise @lib.UserError {
  if !(x == x2 && y == y2 && revert == revert2) {
    let (x, y) = if revert { (y, x) } else { (x, y) }
    let (x2, y2) = if revert2 { (y2, x2) } else { (x2, y2) }
    // This is a case where one would like to highlight two locations!
    @lib.user_err(
      @lib.strbrk("Found ") +
      @lib.str(x) +
      @lib.strbrk(" matching ") +
      @lib.str(y) +
      @lib.strbrk(" while ") +
      @lib.str(x2) +
      @lib.strbrk(" matching ") +
      @lib.str(y2) +
      @lib.strbrk(" was first found."),
      loc?,
    )
  }
}

///|
fn nops_mem_recursive_pair(
  p : (String, String),
  l : @list.List[(String, String)],
) -> Bool {
  l.contains(p)
}

///|
/// [List.add_set]
fn nops_add_set(
  p : (String, String),
  l : @list.List[(String, String)],
) -> @list.List[(String, String)] {
  if l.contains(p) {
    l
  } else {
    l.prepend(p)
  }
}

///|
/// [recursive_pattern_kind]
priv enum NopsRecursivePatternKind {
  /// in reverse order
  RecursiveTerms(Bool)
  /// in reverse order
  RecursiveBinders(Bool)
}

///|
fn nops_compare_recursive_parts(
  recvars : @list.List[(String, String)],
  found : Ref[NopsFoundVariables],
  f : (@pretyping.GlobConstr) -> NotationConstr raise,
  f2 : (@pretyping.GlobConstr) -> NotationConstr raise,
  parts : (@pretyping.GlobConstr, @pretyping.GlobConstr),
) -> NotationConstr raise {
  let (iterator, subc) = parts
  let diff : Ref[(String, String, NopsRecursivePatternKind)?] = Ref(None)
  let terminator : Ref[@pretyping.GlobConstr?] = Ref(None)
  let treat_binder = (
    loc : @lib.Loc?,
    x : @kernel.Name,
    y : @kernel.Name,
    t_x : @pretyping.GlobConstr?,
    t_y : @pretyping.GlobConstr?,
  ) => {
    match (x, y) {
      (Name(x), Name(y)) if nops_mem_recursive_pair((x, y), recvars) ||
        nops_mem_recursive_pair((y, x), recvars) => {
        // We found a binding position where it differs
        nops_check_is_hole(x, t_x)
        nops_check_is_hole(y, t_y)
        let revert = nops_mem_recursive_pair((y, x), recvars)
        let (x, y) = if revert { (y, x) } else { (x, y) }
        match diff.val {
          None => diff.val = Some((x, y, RecursiveBinders(revert)))
          Some((x2, y2, RecursiveBinders(revert2))) =>
            nops_check_pair_matching(loc, x, y, x2, y2, revert, revert2)
          Some((x2, y2, RecursiveTerms(revert2))) => {
            // Recursive binders have precedence: they can be coerced to
            // terms but not reciprocally
            nops_check_pair_matching(loc, x, y, x2, y2, revert, revert2)
            diff.val = Some((x, y, RecursiveBinders(revert)))
          }
        }
        true
      }
      _ => x == y
    }
  }
  fn aux(c1 : @pretyping.GlobConstr, c2 : @pretyping.GlobConstr) -> Bool raise {
    let tb : (
      @kernel.Name,
      @kernel.Name,
      @pretyping.GlobConstr?,
      @pretyping.GlobConstr?,
    ) -> Bool raise = (x, y, tx, ty) => treat_binder(c1.loc, x, y, tx, ty)
    match (c1.get(), c2.get()) {
      (GVar(v), _) if v == ldots_var => {
        // We found the pattern
        guard terminator.val is None else {
          abort("Assert_failure: Notation_ops.compare_recursive_parts")
        }
        terminator.val = Some(c2)
        true
      }
      (GApp(f, l1), GApp(term, l2)) =>
        match f.get() {
          GVar(v) if v == ldots_var => {
            // We found the pattern, but there are extra arguments (this
            // allows e.g. alternative (recursive) notation of application)
            guard terminator.val is None else {
              abort("Assert_failure: Notation_ops.compare_recursive_parts")
            }
            terminator.val = Some(term)
            nops_for_all2eq((a, b) => aux(a, b), l1, l2)
          }
          _ => @pretyping.mk_glob_constr_eq((a, b) => aux(a, b), tb, c1, c2)
        }
      (GVar(x), GVar(y)) if nops_mem_recursive_pair((x, y), recvars) ||
        nops_mem_recursive_pair((y, x), recvars) => {
        // We found the position where it differs
        let revert = nops_mem_recursive_pair((y, x), recvars)
        let (x, y) = if revert { (y, x) } else { (x, y) }
        match diff.val {
          None => {
            diff.val = Some((x, y, RecursiveTerms(revert)))
            true
          }
          Some((x2, y2, RecursiveTerms(revert2)))
          | Some((x2, y2, RecursiveBinders(revert2))) => {
            nops_check_pair_matching(c1.loc, x, y, x2, y2, revert, revert2)
            true
          }
        }
      }
      _ => @pretyping.mk_glob_constr_eq((a, b) => aux(a, b), tb, c1, c2)
    }
  }

  if aux(iterator, subc) {
    let get_terminator = () => {
      match terminator.val {
        Some(t) => t
        None => abort("Invalid_argument: Option.get")
      }
    }
    match diff.val {
      None => {
        let loc1 = @pretyping.loc_of_glob_constr(iterator)
        let loc2 = @pretyping.loc_of_glob_constr(get_terminator())
        // Here, we would need a loc made of several parts ...
        @lib.user_err(
          @lib.str("Both ends of the recursive pattern are the same."),
          loc?=nops_subtract_loc(loc1, loc2),
        )
      }
      Some((x, y, RecursiveTerms(revert))) => {
        // By arbitrary convention, we use the second variable of the pair
        // as the place-holder for the iterator
        let iterator = f2(
          if revert {
            iterator
          } else {
            nops_subst_glob_vars(
              @list.List([(x, @lib.DAst::make(@pretyping.GVar(y)))]),
              iterator,
            )
          },
        )
        // found variables have been collected by compare_constr
        found.val = {
          ..found.val,
          vars: found.val.vars.filter(v => v != y),
          recursive_term_vars: nops_add_set(
            (x, y),
            found.val.recursive_term_vars,
          ),
        }
        NList(x, y, iterator, f(get_terminator()), revert)
      }
      Some((x, y, RecursiveBinders(revert))) => {
        let iterator = f2(
          if revert {
            iterator
          } else {
            nops_subst_glob_vars(
              @list.List([(x, @lib.DAst::make(@pretyping.GVar(y)))]),
              iterator,
            )
          },
        )
        // found have been collected by compare_constr
        found.val = {
          ..found.val,
          vars: found.val.vars.filter(v => v != y),
          recursive_binders_vars: nops_add_set(
            (x, y),
            found.val.recursive_binders_vars,
          ),
        }
        NBinderList(x, y, iterator, f(get_terminator()), revert)
      }
    }
  } else {
    raise NopsNotFound
  }
}

///|
/// Shared state of [notation_constr_and_vars_of_glob_constr].
priv struct NopsNtnCtx {
  recvars : @list.List[(String, String)]
  found : Ref[NopsFoundVariables]
  forgetful : Ref[Forgetfulness]
}

///|
/// [aux]: turn a glob_constr into a notation_constr by first trying to
/// find a recursive pattern.
fn nops_ntn_aux(
  ctx : NopsNtnCtx,
  c : @pretyping.GlobConstr,
) -> NotationConstr raise {
  let keepfound = ctx.found.val
  // n^2 complexity but small and done only once per notation
  try {
    let parts = nops_split_at_recursive_part(c)
    nops_compare_recursive_parts(
      ctx.recvars,
      ctx.found,
      x => nops_ntn_aux(ctx, x),
      x => nops_ntn_aux2(ctx, x),
      parts,
    )
  } catch {
    NopsNotFound => {
      ctx.found.val = keepfound
      match c.get() {
        GApp(t, More(_, tail=Empty)) =>
          match t.get() {
            GVar(f) if f == ldots_var =>
              // Fall on the second part of the recursive pattern w/o
              // having found the first part
              @lib.user_err(
                @lib.str("Cannot find where the recursive pattern starts."),
                loc?=t.loc,
              )
            _ => nops_ntn_aux2(ctx, c)
          }
        _ => nops_ntn_aux2(ctx, c)
      }
    }
    e => raise e
  }
}

///|
fn nops_ntn_aux_opt(
  ctx : NopsNtnCtx,
  o : @pretyping.GlobConstr?,
) -> NotationConstr? raise {
  match o {
    None => None
    Some(c) => Some(nops_ntn_aux(ctx, c))
  }
}

///|
fn nops_ntn_aux_type(
  ctx : NopsNtnCtx,
  t : @pretyping.GlobConstr,
) -> NotationConstr? raise {
  match t.get() {
    GHole(GBinderType(_)) => None
    _ => Some(nops_ntn_aux(ctx, t))
  }
}

///|
/// [aux']
fn nops_ntn_aux2(
  ctx : NopsNtnCtx,
  x : @pretyping.GlobConstr,
) -> NotationConstr raise {
  let found = ctx.found
  let aux = (c : @pretyping.GlobConstr) => nops_ntn_aux(ctx, c)
  match x.get() {
    GVar(id) => {
      if id != ldots_var {
        nops_add_id(found, id)
      }
      NVar(id)
    }
    // Encoding @foo
    GApp(g, Empty) => NApp(aux(g), @list.List([]))
    GApp(g, args) => {
      // Treat applicative notes as binary nodes
      let arr = args.to_array()
      let a = arr[arr.length() - 1]
      let args = @list.List(arr[0:arr.length() - 1])
      let hd = aux(@lib.DAst::make(@pretyping.GApp(g, args)))
      nops_mk_napp1(hd, aux(a))
    }
    GProj(p, args, c) => NProj(p, args.map(aux), aux(c))
    GLambda(na, _, _, ty, c) => {
      nops_add_name(found, na)
      NLambda(na, nops_ntn_aux_type(ctx, ty), aux(c))
    }
    GProd(na, _, _, ty, c) => {
      nops_add_name(found, na)
      NProd(na, nops_ntn_aux_type(ctx, ty), aux(c))
    }
    GLetIn(na, _, b, t, c) => {
      nops_add_name(found, na)
      NLetIn(na, aux(b), nops_ntn_aux_opt(ctx, t), aux(c))
    }
    GCases(sty, rtntypopt, tml, eqnl) => {
      let f = (cl : @pretyping.CasesClause) => {
        let (idl, pat, rhs) = cl.v
        idl.each(id => nops_add_id(found, id))
        (pat, aux(rhs))
      }
      let rtn = nops_ntn_aux_opt(ctx, rtntypopt)
      let tml2 = tml.map(t => {
        let (tm, (na, x)) = t
        nops_add_name(found, na)
        match x {
          None => ()
          Some({ v: (_, nl), .. }) => nl.each(na => nops_add_name(found, na))
        }
        (
          aux(tm),
          (
            na,
            match x {
              None => None
              Some({ v: (ind, nal), .. }) => Some((ind, nal))
            },
          ),
        )
      })
      NCases(sty, rtn, tml2, eqnl.map(f))
    }
    GLetTuple(nal, (na, po), b, c) => {
      nops_add_name(found, na)
      nal.each(na => nops_add_name(found, na))
      NLetTuple(nal, (na, nops_ntn_aux_opt(ctx, po)), aux(b), aux(c))
    }
    GIf(c, (na, po), b1, b2) => {
      nops_add_name(found, na)
      NIf(aux(c), (na, nops_ntn_aux_opt(ctx, po)), aux(b1), aux(b2))
    }
    GRec(fk, idl, dll, tl, bl) => {
      idl.each(id => nops_add_id(found, id))
      let dll = dll.map(dl => {
        dl.map(d => {
          let (na, _, bk, oc, b) = d
          if bk != Explicit {
            @lib.user_err(
              @lib.str("Binders marked as implicit not allowed in notations."),
            )
          }
          nops_add_name(found, na)
          (na, nops_ntn_aux_opt(ctx, oc), aux(b))
        })
      })
      NRec(fk, idl, dll, tl.map(aux), bl.map(aux))
    }
    GCast(c, k, t) => {
      if k is None {
        ctx.forgetful.val = { ..ctx.forgetful.val, forget_volatile_cast: true, }
      }
      NCast(aux(c), k, aux(t))
    }
    GSort(s) => NSort(s)
    GInt(i) => NInt(i)
    GFloat(f) => NFloat(f)
    GString(s) => NString(s)
    GHole(w) => NHole(w)
    GGenarg(arg) => {
      ctx.forgetful.val = { ..ctx.forgetful.val, forget_ltac: true, }
      NGenarg(arg)
    }
    GRef(r, u) => NRef(r, u)
    GArray(_, t, def, ty) => NArray(t.map(aux), aux(def), aux(ty))
    GEvar(_) | GPatVar(_) =>
      @lib.user_err(@lib.str("Existential variables not allowed in notations."))
  }
}

///|
fn nops_notation_constr_and_vars_of_glob_constr(
  recvars : @list.List[(String, String)],
  a : @pretyping.GlobConstr,
) -> (NotationConstr, NopsFoundVariables, Forgetfulness) raise {
  let ctx : NopsNtnCtx = {
    recvars,
    found: Ref({
      vars: @list.List([]),
      recursive_term_vars: @list.List([]),
      recursive_binders_vars: @list.List([]),
    }),
    forgetful: Ref({ forget_ltac: false, forget_volatile_cast: false, }),
  }
  let t = nops_ntn_aux(ctx, a)
  // Side effect
  (t, ctx.found.val, ctx.forgetful.val)
}

///|
/// Flattening of a pair-tree leaf: the function [f] that
/// [make_iterated_pairs] accumulates ([fun (x,y) -> f x @ f y] at each
/// level, the identity [fun (x,y) -> [x;y]] at the first).
fn nops_raw_leaf_names(l : NotationRawLeaf[String]) -> @list.List[String] {
  match l {
    NtnRawLeaf(x) => @list.List([x])
    NtnRawPair(x, y) => nops_raw_leaf_names(x).concat(nops_raw_leaf_names(y))
  }
}

///|
/// [make_iterated_pairs (fun (x,y) -> [x;y])] on the regular representation
/// of [notation_raw_type] (see [NotationRawLeaf]).
fn nops_make_iterated_pairs(t : NotationRawType[String]) -> @list.List[String] {
  match t {
    NtnRawTypeVar(x) => nops_raw_leaf_names(x)
    NtnRawTypeVarList(typ) => nops_make_iterated_pairs(typ)
    NtnRawTypeVarTuple(typs) => typs.flat_map(nops_make_iterated_pairs)
  }
}

///|
/// [pairs_of_notation]
fn nops_pairs_of_notation(t : NotationRawType[String]) -> @list.List[String] {
  match t {
    NtnRawTypeVar(_) => @list.List([])
    NtnRawTypeVarList(typ) => nops_make_iterated_pairs(typ)
    NtnRawTypeVarTuple(l) => l.flat_map(nops_pairs_of_notation)
  }
}

///|
fn nops_check_variables_and_reversibility(
  nenv : NotationInterpEnv,
  fv : NopsFoundVariables,
) -> @list.List[String] raise @lib.UserError {
  let found = fv.vars
  let foundrec = fv.recursive_term_vars
  let foundrecbinding = fv.recursive_binders_vars
  let injective : Ref[@list.List[String]] = Ref(@list.List([]))
  let recvars = nenv.ninterp_raw_types.map(nops_pairs_of_notation)
  // We have iterated tuples (pairs, pairs of pairs, etc.) where the first
  // name is the reference
  let recvars = recvars.filter(l => !l.is_empty())
  let useless_vars = recvars.fold(init=@sorted_set.SortedSet::empty(), (
    accu : @sorted_set.SortedSet[String],
    l,
  ) => l.drop(1).fold(init=accu, (s, x) => s.insert(x)))
  let vars = nenv.ninterp_var_type.filter((y, _) => !useless_vars.contains(y))
  let check_recvar = (x : String) => {
    if found.contains(x) {
      @lib.user_err(
        @lib.str(x) +
        @lib.strbrk(" should only be used in the recursive part of a pattern."),
      )
    }
  }
  let check = (p : (String, String)) => {
    check_recvar(p.0)
    check_recvar(p.1)
  }
  foundrec.each(check)
  foundrecbinding.each(check)
  let mem_assoc = (x : String, l : @list.List[(String, String)]) => {
    l.any(p => p.0 == x)
  }
  let mem_assoc_sym = (x : String, l : @list.List[(String, String)]) => {
    l.any(p => p.1 == x)
  }
  let check_bound = (x : String) => {
    if !found.contains(x) {
      if mem_assoc(x, foundrec) ||
        mem_assoc(x, foundrecbinding) ||
        mem_assoc_sym(x, foundrec) ||
        mem_assoc_sym(x, foundrecbinding) {
        @lib.user_err(
          @lib.str(
            x +
            " should not be bound in a recursive pattern of the right-hand side.",
          ),
        )
      } else {
        injective.val = injective.val.prepend(x)
      }
    }
  }
  let check_pair = (
    s : String,
    x : String,
    y : String,
    where_ : @list.List[(String, String)],
  ) => {
    if !nops_mem_recursive_pair((x, y), where_) {
      @lib.user_err(
        @lib.strbrk("in the right-hand side, ") +
        @lib.str(x) +
        @lib.str(" and ") +
        @lib.str(y) +
        @lib.strbrk(" should appear in ") +
        @lib.str(s) +
        @lib.str(" position as part of a recursive pattern."),
      )
    }
  }
  // TEMPORARY : no iteration
  let recvars = recvars.fold(init=@sorted_map.SortedMap::empty(), (
    m : @sorted_map.SortedMap[String, String],
    l,
  ) => {
    match l {
      More(a, tail=More(b, tail=_)) => m.insert(a, b)
      _ => abort("Failure: hd")
    }
  })
  let check_type = (x : String, typ : NotationVarInternalizationType) => {
    match typ {
      NtnInternTypeAny(_) =>
        match recvars.get(x) {
          Some(y) => check_pair("term", x, y, foundrec)
          None => check_bound(x)
        }
      NtnInternTypeOnlyBinder =>
        match recvars.get(x) {
          Some(y) => check_pair("binding", x, y, foundrecbinding)
          None => check_bound(x)
        }
    }
  }
  vars.each(check_type)
  injective.val.rev()
}

///|
fn nops_is_forgetful(f : Forgetfulness) -> Bool {
  f.forget_ltac || f.forget_volatile_cast
}

///|
/// [notation_constr_of_glob_constr nenv a]: translate a [glob_constr] into
/// a notation given the list of variables bound by the notation; also
/// interpret recursive patterns.
pub fn notation_constr_of_glob_constr(
  nenv : NotationInterpEnv,
  a : @pretyping.GlobConstr,
) -> (NotationConstr, ReversibilityStatus) raise {
  let recvars = nenv.ninterp_raw_types.map(nops_pairs_of_notation)
  // TEMPORARY : no iteration
  let recvars = recvars
    .filter(l => !l.is_empty())
    .map(l => {
      match l {
        More(a, tail=More(b, tail=_)) => (a, b)
        _ => abort("Failure: hd")
      }
    })
  let (a, found, forgetful) = nops_notation_constr_and_vars_of_glob_constr(
    recvars, a,
  )
  let injective = nops_check_variables_and_reversibility(nenv, found)
  let status = if nops_is_forgetful(forgetful) {
    Forgetful(forgetful)
  } else {
    match injective {
      Empty => APrioriReversible
      l => NonInjective(l)
    }
  }
  (a, status)
}

// ---------------------------------------------------------------------------
// Substitution of kernel names, avoiding a list of bound identifiers

///|
fn nops_notation_constr_of_constr(
  flags : @pretyping.DetypeFlags,
  avoid : (@engine.Generator[@engine.Fresh], @engine.Fresh),
  t : @kernel.Constr,
) -> (NotationConstr, ReversibilityStatus) raise {
  let env = @library.Global::env()
  let evd = @engine.EvarMap::from_env(env)
  let t = @pretyping.detype(Now, flags~, avoid~, env, evd, t)
  let nenv : NotationInterpEnv = {
    ninterp_var_type: @sorted_map.SortedMap::empty(),
    ninterp_raw_types: @list.List([]),
  }
  notation_constr_of_glob_constr(nenv, t)
}

///|
fn[A] nops_list_smart_map(f : (A) -> A, l : @list.List[A]) -> @list.List[A] {
  match l {
    Empty => l
    More(x, tail=tl) => {
      let x2 = f(x)
      let tl2 = nops_list_smart_map(f, tl)
      if physical_equal(x2, x) && physical_equal(tl2, tl) {
        l
      } else {
        tl2.prepend(x2)
      }
    }
  }
}

///|
fn[A] nops_option_smart_map(f : (A) -> A, o : A?) -> A? {
  match o {
    None => o
    Some(x) => {
      let x2 = f(x)
      if physical_equal(x2, x) {
        o
      } else {
        Some(x2)
      }
    }
  }
}

///|
fn[A] nops_array_smart_map(f : (A) -> A, a : Array[A]) -> Array[A] {
  let mut changed = false
  let r = a.map(x => {
    let x2 = f(x)
    if !physical_equal(x2, x) {
      changed = true
    }
    x2
  })
  if changed {
    r
  } else {
    a
  }
}

///|
fn nops_subst_pat(
  subst : @kernel.Substitution,
  pat : @pretyping.CasesPattern,
) -> @pretyping.CasesPattern {
  match pat.get() {
    PatVar(_) => pat
    PatCstr(c, cpl, n) => {
      let kn = c.ind.mind
      let kn2 = @kernel.subst_mind(subst, kn)
      let cpl2 = nops_list_smart_map(p => nops_subst_pat(subst, p), cpl)
      if physical_equal(kn2, kn) && physical_equal(cpl2, cpl) {
        pat
      } else {
        @lib.DAst::make(
          @pretyping.PatCstr(
            { ind: { mind: kn2, idx: c.ind.idx, }, idx: c.idx, },
            cpl2,
            n,
          ),
          loc?=pat.loc,
        )
      }
    }
  }
}

///|
fn nops_subst_notation_constr(
  subst : @kernel.Substitution,
  bound : (@engine.Generator[@engine.Fresh], @engine.Fresh),
  raw : NotationConstr,
) -> NotationConstr {
  let sub = (r : NotationConstr) => nops_subst_notation_constr(subst, bound, r)
  match raw {
    NRef(ref_, u) => {
      let (ref2, t) = @library.subst_global(subst, ref_)
      if physical_equal(ref2, ref_) {
        raw
      } else {
        match t {
          None => NRef(ref2, u)
          Some(t) => {
            let flags = @pretyping.DetypeFlags::current()
            nops_notation_constr_of_constr(
              flags,
              bound,
              t.univ_abstracted_value,
            ).0 catch {
              e =>
                abort(
                  "Notation_ops.subst_notation_constr: " +
                  @lib.string_of_ppcmds(@lib.CErrors::print(e)),
                )
            }
          }
        }
      }
    }
    NVar(_) => raw
    NApp(r, rl) => {
      let r2 = sub(r)
      let rl2 = nops_list_smart_map(sub, rl)
      if physical_equal(r2, r) && physical_equal(rl2, rl) {
        raw
      } else {
        NApp(r2, rl2)
      }
    }
    NProj((cst, u), rl, r) => {
      let ref_ = @kernel.GlobRef::ConstRef(cst)
      let (ref2, t) = @library.subst_global(subst, ref_)
      guard t is None else {
        abort("Assert_failure: Notation_ops.subst_notation_constr")
      }
      let rl2 = nops_list_smart_map(sub, rl)
      let r2 = sub(r)
      if physical_equal(ref2, ref_) &&
        physical_equal(rl2, rl) &&
        physical_equal(r2, r) {
        raw
      } else {
        let cst2 = match ref2 {
          ConstRef(c) => c
          _ => abort("Anomaly: destConstRef")
        }
        NProj((cst2, u), rl2, r2)
      }
    }
    NList(id1, id2, r1, r2, b) => {
      let r1p = sub(r1)
      let r2p = sub(r2)
      if physical_equal(r1p, r1) && physical_equal(r2p, r2) {
        raw
      } else {
        NList(id1, id2, r1p, r2p, b)
      }
    }
    NLambda(n, r1, r2) => {
      let r1p = nops_option_smart_map(sub, r1)
      let r2p = sub(r2)
      if physical_equal(r1p, r1) && physical_equal(r2p, r2) {
        raw
      } else {
        NLambda(n, r1p, r2p)
      }
    }
    NProd(n, r1, r2) => {
      let r1p = nops_option_smart_map(sub, r1)
      let r2p = sub(r2)
      if physical_equal(r1p, r1) && physical_equal(r2p, r2) {
        raw
      } else {
        NProd(n, r1p, r2p)
      }
    }
    NBinderList(id1, id2, r1, r2, b) => {
      let r1p = sub(r1)
      let r2p = sub(r2)
      if physical_equal(r1p, r1) && physical_equal(r2p, r2) {
        raw
      } else {
        NBinderList(id1, id2, r1p, r2p, b)
      }
    }
    NLetIn(n, r1, t, r2) => {
      let r1p = sub(r1)
      let tp = nops_option_smart_map(sub, t)
      let r2p = sub(r2)
      if physical_equal(r1p, r1) &&
        physical_equal(t, tp) &&
        physical_equal(r2p, r2) {
        raw
      } else {
        NLetIn(n, r1p, tp, r2p)
      }
    }
    NCases(sty, rtntypopt, rl, branches) => {
      let rtntypopt2 = nops_option_smart_map(sub, rtntypopt)
      let rl2 = nops_list_smart_map(
        x => {
          let (a, (n, signopt)) = x
          let a2 = sub(a)
          let signopt2 = match signopt {
            None => None
            Some(z) => {
              let (ind, nal) : (@kernel.Inductive, @list.List[@kernel.Name]) = z
              let indkn2 = @kernel.subst_mind(subst, ind.mind)
              if physical_equal(ind.mind, indkn2) {
                Some(z)
              } else {
                Some(({ mind: indkn2, idx: ind.idx, }, nal))
              }
            }
          }
          if physical_equal(a2, a) && physical_equal(signopt2, signopt) {
            x
          } else {
            (a2, (n, signopt2))
          }
        },
        rl,
      )
      let branches2 = nops_list_smart_map(
        branch => {
          let (cpl, r) = branch
          let cpl2 = nops_list_smart_map(p => nops_subst_pat(subst, p), cpl)
          let r2 = sub(r)
          if physical_equal(cpl2, cpl) && physical_equal(r2, r) {
            branch
          } else {
            (cpl2, r2)
          }
        },
        branches,
      )
      if physical_equal(rtntypopt2, rtntypopt) &&
        physical_equal(rl2, rl) &&
        physical_equal(branches2, branches) {
        raw
      } else {
        NCases(sty, rtntypopt2, rl2, branches2)
      }
    }
    NLetTuple(nal, (na, po), b, c) => {
      let po2 = nops_option_smart_map(sub, po)
      let b2 = sub(b)
      let c2 = sub(c)
      if physical_equal(po2, po) &&
        physical_equal(b2, b) &&
        physical_equal(c2, c) {
        raw
      } else {
        NLetTuple(nal, (na, po2), b2, c2)
      }
    }
    NIf(c, (na, po), b1, b2) => {
      let po2 = nops_option_smart_map(sub, po)
      let b1p = sub(b1)
      let b2p = sub(b2)
      let c2 = sub(c)
      if physical_equal(po2, po) &&
        physical_equal(b1p, b1) &&
        physical_equal(b2p, b2) &&
        physical_equal(c2, c) {
        raw
      } else {
        NIf(c2, (na, po2), b1p, b2p)
      }
    }
    NRec(fk, idl, dll, tl, bl) => {
      let dll2 = nops_array_smart_map(
        dl => {
          nops_list_smart_map(
            x => {
              let (na, oc, b) = x
              let oc2 = nops_option_smart_map(sub, oc)
              let b2 = sub(b)
              if physical_equal(oc2, oc) && physical_equal(b2, b) {
                x
              } else {
                (na, oc2, b2)
              }
            },
            dl,
          )
        },
        dll,
      )
      let tl2 = nops_array_smart_map(sub, tl)
      let bl2 = nops_array_smart_map(sub, bl)
      if physical_equal(dll2, dll) &&
        physical_equal(tl2, tl) &&
        physical_equal(bl2, bl) {
        raw
      } else {
        NRec(fk, idl, dll2, tl2, bl2)
      }
    }
    NSort(_) => raw
    NInt(_) => raw
    NFloat(_) => raw
    NString(_) => raw
    NHole(knd) => {
      let nknd = match knd {
        GImplicitArg(ref_, i, b) => {
          let (nref, _) = @library.subst_global(subst, ref_)
          if physical_equal(nref, ref_) {
            knd
          } else {
            GImplicitArg(nref, i, b)
          }
        }
        _ => knd
      }
      if physical_equal(nknd, knd) {
        raw
      } else {
        NHole(nknd)
      }
    }
    NGenarg(arg) => {
      let arg2 = @pretyping.Gensubst::constr_subst(subst, arg)
      if physical_equal(arg2, arg) {
        raw
      } else {
        NGenarg(arg2)
      }
    }
    NCast(r1, k, t) => {
      let r1p = sub(r1)
      let t2 = sub(t)
      if physical_equal(r1p, r1) && physical_equal(t2, t) {
        raw
      } else {
        NCast(r1p, k, t2)
      }
    }
    NArray(t, def, ty) => {
      let def2 = sub(def)
      let t2 = nops_array_smart_map(sub, t)
      let ty2 = sub(ty)
      if physical_equal(def2, def) &&
        physical_equal(t2, t) &&
        physical_equal(ty2, ty) {
        raw
      } else {
        NArray(t2, def2, ty2)
      }
    }
  }
}

///|
/// [subst_interpretation subst (metas,pat)]: substitution of kernel names
/// in interpretation data.
pub fn subst_interpretation(
  subst : @kernel.Substitution,
  i : Interpretation,
) -> Interpretation {
  let (metas, pat) = i
  let bound = metas.fold(init=@engine.Fresh::empty(), (accu, p) => accu.add(p.0))
  (
    metas,
    nops_subst_notation_constr(subst, (@engine.Generator::fresh(), bound), pat),
  )
}
