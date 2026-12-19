// Port of proofs/logic.ml: the legacy refiner errors and the structural
// rules of the proof engine (moving, reordering and converting hypotheses).
//
// Deviations:
// - [refiner_error] is [RefinerErrorKind]; [RefinerError] is a suberror
//   carrying the environment, evar map and kind. As in OCaml no printer is
//   registered here (it is in [Himsg]).
// - [cannot_move_hyp] is the struct [CannotMoveHypInfo] (fields [from_],
//   [hto], [hyp]).
// - The internal queue of [reorder_context] uses arrays; its [Not_found]
//   cases are invariant violations (the queue and the map always hold the
//   same identifiers when [find_q] is called) and [abort].
// - [split_sign] reaching the end of the context after the membership
//   check ([assert false]) aborts.
// - Error printers ([SelfReferringHyp], [CannotMoveHyp]) are registered at
//   initialisation in [fn init].

///|
/// Logic.refiner_error
pub(all) enum RefinerErrorKind {
  // Errors raised by the refiner
  UnresolvedBindings(@list.List[@kernel.Name])
  CannotApply(@kernel.Constr, @kernel.Constr)
  NonLinearProof(@kernel.Constr)
  // Errors raised by the tactics
  IntroNeedsProduct
  NoSuchHyp(String)
}

///|
/// Logic.RefinerError
pub(all) suberror RefinerError {
  RefinerError(@kernel.Env, @engine.EvarMap, RefinerErrorKind)
}

///|
/// Logic.error_no_such_hypothesis
pub fn[T] error_no_such_hypothesis(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
) -> T raise RefinerError {
  raise RefinerError(env, sigma, NoSuchHyp(id))
}

// Implementation of the structural rules (moving and deleting hypotheses
// around): reordering of the context.
//
// Do the minimum of swaps so that the given order is a sub-order of the
// result. For instance, two unmentioned hyps are not swapped. Choice: the
// mentioned hyps can only be moved back with respect to the others.

///|
priv struct MoveQueue {
  m : @sorted_map.SortedMap[String, (@kernel.VarStatus, @kernel.NamedDecl)]
  l : @list.List[(String, @sorted_set.SortedSet[String])]
}

///|
fn mt_q() -> MoveQueue {
  { m: @sorted_map.SortedMap::empty(), l: @list.List([]), }
}

///|
fn push_val(y : String, q : MoveQueue) -> MoveQueue {
  match q.l {
    Empty => q
    More((x, l), tail=rest) => { m: q.m, l: rest.prepend((x, l.insert(y))), }
  }
}

///|
fn push_item(
  x : String,
  v : (@kernel.VarStatus, @kernel.NamedDecl),
  q : MoveQueue,
) -> MoveQueue {
  { m: q.m.insert(x, v), l: q.l.prepend((x, @sorted_set.SortedSet::empty())), }
}

///|
fn mem_q(x : String, q : MoveQueue) -> Bool {
  q.m.contains(x)
}

///|
fn find_q(
  x : String,
  q : MoveQueue,
) -> (
  ((@kernel.VarStatus, @kernel.NamedDecl), @sorted_set.SortedSet[String]),
  MoveQueue,
) {
  let v = match q.m.get(x) {
    Some(v) => v
    None => abort("Logic.find_q: Not_found")
  }
  let m2 = q.m.remove(x)
  let items = q.l.to_array()
  let mut accs : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  let acc : Array[(String, @sorted_set.SortedSet[String])] = []
  for i = 0; i < items.length(); i = i + 1 {
    let (x1, l) = items[i]
    if i == items.length() - 1 {
      if x1 == x {
        return ((v, accs.union(l)), { m: m2, l: @list.List(acc), })
      } else {
        abort("Logic.find_q: Not_found")
      }
    } else {
      let (x2, l2) = items[i + 1]
      if x1 == x {
        let rest : Array[(String, @sorted_set.SortedSet[String])] = acc.copy()
        rest.push((x2, l.union(l2).insert(x)))
        for k = i + 2; k < items.length(); k = k + 1 {
          rest.push(items[k])
        }
        return ((v, accs.union(l)), { m: m2, l: @list.List(rest), })
      } else {
        accs = l.union(accs)
        acc.push(items[i])
      }
    }
  }
  abort("Logic.find_q: Not_found")
}

///|
/// The local [occur_vars_in_decl] of logic.ml (on the global variables of
/// the declaration).
fn logic_occur_vars_in_decl(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hyps : @sorted_set.SortedSet[String],
  d : @kernel.NamedDecl,
) -> Bool {
  if hyps.is_empty() {
    false
  } else {
    let ohyps = @engine.global_vars_set_of_decl(env, sigma, d)
    hyps.iter().any(h => ohyps.contains(h))
  }
}

///|
fn reorder_context(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sign : @kernel.NamedContextVal,
  ord : @list.List[String],
) -> @kernel.NamedContextVal raise {
  let ords = ord.fold(init=@sorted_set.SortedSet::empty(), (s, x) => s.insert(x))
  if ord.length() != ords.length() {
    @lib.user_err(@lib.str("Order list has duplicates"))
  }
  let mut ord = ord
  let mut expected = ords
  let mut ctxt_head = sign
  let mut moved_hyps = mt_q()
  let mut ctxt_tail : @list.List[(@kernel.VarStatus, @kernel.NamedDecl)] = @list.List([],
  )
  while true {
    match ord {
      Empty =>
        return ctxt_tail.fold(init=ctxt_head, (accu, sd) => {
          accu.push(sd.0, sd.1)
        })
      More(top, tail=ord2) if mem_q(top, moved_hyps) => {
        let (((status, d), h), mh) = find_q(top, moved_hyps)
        if logic_occur_vars_in_decl(env, sigma, h, d) {
          let inter = h.intersection(
            @engine.global_vars_set_of_decl(env, sigma, d),
          )
          @lib.user_err(
            @lib.str("Cannot move declaration ") +
            @lib.str(top) +
            @lib.spc() +
            @lib.str("before ") +
            @lib.pr_sequence(
              @lib.str,
              @list.List(@kernel.id_set_elements(inter)),
            ) +
            @lib.str("."),
          )
        }
        ord = ord2
        moved_hyps = mh
        ctxt_tail = ctxt_tail.prepend((status, d))
      }
      More(top, ..) =>
        match @engine.match_named_context_val(ctxt_head) {
          None => error_no_such_hypothesis(env, sigma, top)
          Some((status, d, ctxt)) => {
            let x = d.id()
            if expected.contains(x) {
              expected = expected.remove(x)
              ctxt_head = ctxt
              moved_hyps = push_item(x, (status, d), moved_hyps)
            } else {
              ctxt_head = ctxt
              moved_hyps = push_val(x, moved_hyps)
              ctxt_tail = ctxt_tail.prepend((status, d))
            }
          }
        }
    }
  }
  abort("unreachable")
}

///|
fn reorder_val_context(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sign : @kernel.NamedContextVal,
  ord : @list.List[String],
) -> @kernel.NamedContextVal raise {
  match ord {
    // Single variable-free definitions need not be reordered
    Empty | More(_, tail=Empty) => sign
    _ => reorder_context(env, sigma, sign, ord)
  }
}

///|
/// Logic.SelfReferringHyp
pub(all) suberror SelfReferringHyp {
  SelfReferringHyp(String)
}

///|
fn check_decl_position(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sign : @kernel.NamedContextVal,
  d : @kernel.NamedDecl,
) -> @list.List[String] raise SelfReferringHyp {
  let x = d.id()
  let needed = @engine.global_vars_set_of_decl(env, sigma, d)
  let deps = @engine.dependency_closure(env, sigma, sign.env_named_ctx, needed)
  if deps.contains(x) {
    raise SelfReferringHyp(x)
  }
  @list.List(deps).prepend(x)
}

///|
/// Logic.move_location: move destination for hypothesis.
pub(all) enum MoveLocation[Id] {
  /// Move to the position directly _after_ a hypothesis.
  MoveAfter(Id)
  /// Move to the position directly _before_ a hypothesis.
  MoveBefore(Id)
  /// Move to the first position in the context.
  MoveFirst
  /// Move to the last position in the context. This is the default used by
  /// [intro].
  MoveLast
}

///|
/// Logic.pr_move_location
pub fn[A] pr_move_location(
  pr_id : (A) -> @lib.Pp,
  m : MoveLocation[A],
) -> @lib.Pp {
  match m {
    MoveAfter(id) => @lib.brk(1, 1) + @lib.str("after ") + pr_id(id)
    MoveBefore(id) => @lib.brk(1, 1) + @lib.str("before ") + pr_id(id)
    MoveFirst => @lib.str(" at top")
    MoveLast => @lib.str(" at bottom")
  }
}

///|
fn move_location_eq(
  m1 : MoveLocation[String],
  m2 : MoveLocation[String],
) -> Bool {
  match (m1, m2) {
    (MoveAfter(id1), MoveAfter(id2)) => id1 == id2
    (MoveBefore(id1), MoveBefore(id2)) => id1 == id2
    (MoveLast, MoveLast) => true
    (MoveFirst, MoveFirst) => true
    _ => false
  }
}

///|
fn mem_id_context(id : String, ctx : @kernel.NamedContextVal) -> Bool {
  ctx.env_named_map.contains(id)
}

///|
fn split_sign(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hfrom : String,
  l : @kernel.NamedContextVal,
) -> (
  @list.List[(@kernel.VarStatus, @kernel.NamedDecl)],
  @kernel.NamedContextVal,
  (@kernel.VarStatus, @kernel.NamedDecl),
) raise RefinerError {
  if !mem_id_context(hfrom, l) {
    error_no_such_hypothesis(env, sigma, hfrom)
  }
  let mut left : @list.List[(@kernel.VarStatus, @kernel.NamedDecl)] = @list.List([],
  )
  let mut sign = l
  while true {
    match @engine.match_named_context_val(sign) {
      None => abort("Logic.split_sign: hypothesis not found")
      Some((status, d, right)) =>
        if d.id() == hfrom {
          return (left, right, (status, d))
        } else {
          left = left.prepend((status, d))
          sign = right
        }
    }
  }
  abort("unreachable")
}

///|
/// Logic.cannot_move_hyp
pub(all) struct CannotMoveHypInfo {
  from_ : String
  hto : MoveLocation[String]
  hyp : String
}

///|
/// Logic.CannotMoveHyp
pub(all) suberror CannotMoveHyp {
  CannotMoveHyp(CannotMoveHypInfo)
}

///|
fn init_logic() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      SelfReferringHyp(x) =>
        Some(
          @lib.str("Cannot create self-referring hypothesis ") +
          @lib.str(x) +
          @lib.str("."),
        )
      CannotMoveHyp({ from_, hto, hyp, }) =>
        Some(
          @lib.str("Cannot move ") +
          @lib.str(from_) +
          pr_move_location(@lib.str, hto) +
          @lib.str(": it occurs in the declaration of ") +
          @lib.str(hyp) +
          @lib.str("."),
        )
      _ => None
    }
  })
}

///|
fn push_decls(
  prefix : @list.List[(@kernel.VarStatus, @kernel.NamedDecl)],
  sign : @kernel.NamedContextVal,
) -> @kernel.NamedContextVal {
  // List.fold_right push prefix sign
  prefix.rev().fold(init=sign, (sign, sd) => sign.push(sd.0, sd.1))
}

///|
fn push_rev_decls(
  prefix : @list.List[(@kernel.VarStatus, @kernel.NamedDecl)],
  sign : @kernel.NamedContextVal,
) -> @kernel.NamedContextVal {
  // List.fold_left push sign prefix
  prefix.fold(init=sign, (accu, sd) => accu.push(sd.0, sd.1))
}

///|
/// Auxiliary function for the primitive MOVE tactic:
/// [move_hyp toleft (left,(hfrom,typfrom),right) hto] moves hyp [hfrom] at
/// location [hto] which belongs to the hyps on the left side [left] of the
/// full signature if [toleft=true] or to the hyps on the right side [right]
/// if [toleft=false]. Dependent hypotheses are moved accordingly.
fn move_hyp(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  toleft : Bool,
  left : @list.List[(@kernel.VarStatus, @kernel.NamedDecl)],
  declfrom : (@kernel.VarStatus, @kernel.NamedDecl),
  right : @kernel.NamedContextVal,
  hto : MoveLocation[String],
) -> @kernel.NamedContextVal raise CannotMoveHyp {
  let idfrom = declfrom.1.id()
  if toleft {
    // moverec_toleft right [] [declfrom] {idfrom} left
    let ans = right
    let mut first : @list.List[(@kernel.VarStatus, @kernel.NamedDecl)] = @list.List([],
    )
    let mut middle = @list.List::singleton(declfrom)
    let mut midvars : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::singleton(
      idfrom,
    )
    let mut rest = left
    while true {
      match rest {
        Empty => return push_decls(middle, push_decls(first, ans))
        More((_, d), ..) if move_location_eq(hto, MoveBefore(d.id())) =>
          return push_rev_decls(
            rest,
            push_decls(middle, push_decls(first, ans)),
          )
        More((status, d), tail=right2) => {
          let hyp = d.id()
          if logic_occur_vars_in_decl(env, sigma, midvars, d) {
            if !move_location_eq(hto, MoveAfter(hyp)) {
              middle = middle.prepend((status, d))
              midvars = midvars.insert(hyp)
            } else {
              raise CannotMoveHyp({ from_: idfrom, hto, hyp, })
            }
          } else {
            first = first.prepend((status, d))
          }
          if move_location_eq(hto, MoveAfter(hyp)) {
            return push_rev_decls(
              right2,
              push_decls(middle, push_decls(first, ans)),
            )
          }
          rest = right2
        }
      }
    }
    abort("unreachable")
  } else {
    // moverec_toright [] [declfrom] depvars right
    let mut first : @list.List[(@kernel.VarStatus, @kernel.NamedDecl)] = @list.List([],
    )
    let mut middle = @list.List::singleton(declfrom)
    let mut depvars = @engine.global_vars_set_of_decl(env, sigma, declfrom.1)
    let mut r = right
    let right = while true {
      match @engine.match_named_context_val(r) {
        None => break push_rev_decls(first, push_rev_decls(middle, r))
        Some((_, d, _)) if move_location_eq(hto, MoveBefore(d.id())) =>
          break push_rev_decls(first, push_rev_decls(middle, r))
        Some((status, d, right2)) => {
          let hyp = d.id()
          if depvars.contains(hyp) {
            if !move_location_eq(hto, MoveAfter(hyp)) {
              let vars = @engine.global_vars_set_of_decl(env, sigma, d)
              depvars = vars.union(depvars)
              middle = middle.prepend((status, d))
            } else {
              raise CannotMoveHyp({ from_: idfrom, hto, hyp, })
            }
          } else {
            first = first.prepend((status, d))
          }
          if move_location_eq(hto, MoveAfter(hyp)) {
            break push_rev_decls(first, push_rev_decls(middle, right2))
          }
          r = right2
        }
      }
    } nobreak {
      abort("unreachable")
    }
    push_rev_decls(left, right)
  }
}

///|
/// Logic.move_hyp_in_named_context
pub fn move_hyp_in_named_context(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hfrom : String,
  hto : MoveLocation[String],
  sign : @kernel.NamedContextVal,
) -> @kernel.NamedContextVal raise {
  let (left, right, declfrom) = split_sign(env, sigma, hfrom, sign)
  let toleft = match hto {
    MoveLast => true
    MoveAfter(id) | MoveBefore(id) =>
      if mem_id_context(id, right) {
        false
      } else if mem_id_context(id, sign) {
        true
      } else {
        error_no_such_hypothesis(env, sigma, id)
      }
    MoveFirst => false
  }
  move_hyp(env, sigma, toleft, left, declfrom, right, hto)
}

///|
/// Logic.insert_decl_in_named_context
pub fn insert_decl_in_named_context(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  decl : (@kernel.VarStatus, @kernel.NamedDecl),
  hto : MoveLocation[String],
  sign : @kernel.NamedContextVal,
) -> @kernel.NamedContextVal raise CannotMoveHyp {
  move_hyp(env, sigma, false, @list.List([]), decl, sign, hto)
}

///|
/// Logic.convert_hyp: replace the declaration of a hypothesis, checking
/// (if [check]) that it exists and that its type and body are convertible
/// with the old ones; reorder the context (if [reorder]) so that the new
/// declaration comes after the hypotheses it depends on.
pub fn convert_hyp(
  check~ : Bool,
  reorder~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  d : @kernel.NamedDecl,
) -> @kernel.NamedContextVal raise {
  let id = d.id()
  let b = d.get_value()
  let sign = env.named_context_val()
  match sign.env_named_map.get(id) {
    None => if check { error_no_such_hypothesis(env, sigma, id) } else { sign }
    Some(d2) => {
      let c = d2.get_value().map(@engine.of_constr)
      if check &&
        !@pretyping.is_conv(
          env,
          sigma,
          d.get_type(),
          @engine.of_constr(d2.get_type()),
        ) {
        @lib.user_err(
          @lib.str("Incorrect change of the type of ") +
          @lib.str(id) +
          @lib.str("."),
        )
      }
      let body_ok = match (b, c) {
        (None, None) => true
        (Some(b), Some(c)) => @pretyping.is_conv(env, sigma, b, c)
        _ => false
      }
      if check && !body_ok {
        @lib.user_err(
          @lib.str("Incorrect change of the body of ") +
          @lib.str(id) +
          @lib.str("."),
        )
      }
      let sign2 = @kernel.apply_to_hyp(sign, id, (_, status, _, _) => {
        (status, d)
      }) catch {
        HypNotFound => abort("Logic.convert_hyp: hypothesis disappeared")
      }
      if reorder {
        reorder_val_context(
          env,
          sigma,
          sign2,
          check_decl_position(env, sigma, sign, d),
        )
      } else {
        sign2
      }
    }
  }
}
