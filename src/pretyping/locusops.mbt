// Port of pretyping/locusops.ml: utilities on or_var, occurrences and
// clauses.
//
// Deviations: [allHypsAndConcl], [allHyps], [onConcl], [nowhere], [onHyp]
// are [all_hyps_and_concl], [all_hyps], [on_concl], [nowhere], [on_hyp]
// (functions, as MoonBit values cannot be generic). [out_arg] on an
// [ArgVar] is an anomaly ([abort]).

///|
/// [or_var_map]
pub fn[A, B] or_var_map(f : (A) -> B, x : OrVar[A]) -> OrVar[B] {
  match x {
    ArgArg(x) => ArgArg(f(x))
    ArgVar(y) => ArgVar(y)
  }
}

///|
/// [occurrences_map]
pub fn[A, B] occurrences_map(
  f : (@list.List[A]) -> @list.List[B] raise?,
  o : OccurrencesGen[A],
) -> OccurrencesGen[B] raise? {
  match o {
    OnlyOccurrences(l) => {
      let l2 = f(l)
      if l2.is_empty() {
        NoOccurrences
      } else {
        OnlyOccurrences(l2)
      }
    }
    AllOccurrencesBut(l) => {
      let l2 = f(l)
      if l2.is_empty() {
        AllOccurrences
      } else {
        AllOccurrencesBut(l2)
      }
    }
    NoOccurrences => NoOccurrences
    AllOccurrences => AllOccurrences
    AtLeastOneOccurrence => AtLeastOneOccurrence
  }
}

///|
/// [occurrences_count]: a counter of occurrences associated to a list of
/// occurrences.
#derive(Eq, Debug)
struct OccurrencesCount {
  current : Int32
  remaining : @list.List[Int32]
  where_ : (Bool, Int32)
}

///|
/// [error_invalid_occurrence]
pub fn[A] error_invalid_occurrence(
  l : @list.List[Int32],
) -> A raise @lib.UserError {
  let s = if l.length() > 1 { "numbers" } else { "number" }
  @lib.user_err(
    @lib.str("Invalid occurrence " + s + ": ") +
    @lib.prlist_with_sep(@lib.spc, @lib.int, l) +
    @lib.str("."),
  )
}

///|
fn sort_uniquize_int(l : @list.List[Int32]) -> @list.List[Int32] {
  let a = l.to_array()
  a.sort()
  let res : Array[Int32] = []
  for x in a {
    match res.last() {
      Some(y) if y == x => ()
      _ => res.push(x)
    }
  }
  @list.List(res)
}

///|
/// [initialize_occurrence_counter]
pub fn initialize_occurrence_counter(
  occs : OccurrencesGen[Int32],
) -> OccurrencesCount raise @lib.UserError {
  let (nowhere_except_in, occs) = match occs {
    AtLeastOneOccurrence => (false, @list.List([]))
    AllOccurrences => (false, @list.List([]))
    AllOccurrencesBut(l) => (false, sort_uniquize_int(l))
    NoOccurrences => (true, @list.List([]))
    OnlyOccurrences(l) => (true, sort_uniquize_int(l))
  }
  let max = match occs {
    More(n, tail=_) if n <= 0 => error_invalid_occurrence(@list.List([n]))
    Empty => 0
    _ => occs.unsafe_last()
  }
  { current: 0, remaining: occs, where_: (nowhere_except_in, max), }
}

///|
/// [update_occurrence_counter]: increase the occurrence counter by one and
/// tell if the current occurrence is selected.
pub fn update_occurrence_counter(
  c : OccurrencesCount,
) -> (Bool, OccurrencesCount) {
  let (nowhere_except_in, _) = c.where_
  let current = c.current + 1
  match c.remaining {
    More(occ, tail=remaining) if current == occ =>
      (nowhere_except_in, { current, remaining, where_: c.where_, })
    _ =>
      (
        !nowhere_except_in,
        { current, remaining: c.remaining, where_: c.where_, },
      )
  }
}

///|
/// [check_used_occurrences]
pub fn check_used_occurrences(
  c : OccurrencesCount,
) -> Unit raise @lib.UserError {
  if !c.remaining.is_empty() {
    error_invalid_occurrence(c.remaining)
  }
}

///|
/// [occurrences_done]: there are no more occurrences to select and the loop
/// can be shortcut.
pub fn occurrences_done(c : OccurrencesCount) -> Bool {
  let (nowhere_except_in, max) = c.where_
  nowhere_except_in && c.current > max
}

///|
/// [current_occurrence]
pub fn current_occurrence(c : OccurrencesCount) -> Int32 {
  c.current
}

///|
/// [more_specific_occurrences]: there are no more occurrences to select (or
/// unselect) and an inner loop can be shortcut.
pub fn more_specific_occurrences(c : OccurrencesCount) -> Bool {
  let (_, max) = c.where_
  c.current <= max
}

///|
/// [is_selected]
pub fn is_selected(occ : Int32, o : OccurrencesGen[Int32]) -> Bool {
  match o {
    AtLeastOneOccurrence => true
    AllOccurrences => true
    AllOccurrencesBut(l) => !l.contains(occ)
    OnlyOccurrences(l) => l.contains(occ)
    NoOccurrences => false
  }
}

///|
/// [allHypsAndConcl]
pub fn[A] all_hyps_and_concl() -> ClauseExpr[A] {
  { onhyps: None, concl_occs: AllOccurrences, }
}

///|
/// [allHyps]
pub fn[A] all_hyps() -> ClauseExpr[A] {
  { onhyps: None, concl_occs: NoOccurrences, }
}

///|
/// [onConcl]
pub fn[A] on_concl() -> ClauseExpr[A] {
  { onhyps: Some(@list.List([])), concl_occs: AllOccurrences, }
}

///|
/// [nowhere]
pub fn[A] nowhere() -> ClauseExpr[A] {
  { onhyps: Some(@list.List([])), concl_occs: NoOccurrences, }
}

///|
/// [onHyp]
pub fn[A] on_hyp(h : A) -> ClauseExpr[A] {
  {
    onhyps: Some(@list.List([((AllOccurrences, h), InHyp)])),
    concl_occs: NoOccurrences,
  }
}

///|
/// [is_nowhere]
pub fn[A] is_nowhere(c : ClauseExpr[A]) -> Bool {
  match c {
    { onhyps: Some(Empty), concl_occs: NoOccurrences, } => true
    _ => false
  }
}

///|
/// [is_all_occurrences]
pub fn[A] is_all_occurrences(o : OccurrencesGen[A]) -> Bool {
  match o {
    AtLeastOneOccurrence | AllOccurrences => true
    _ => false
  }
}

///|
/// [simple_clause_of]: from [clause] to [simple_clause].
pub fn simple_clause_of(
  enum_hyps : () -> @list.List[String] raise,
  cl : ClauseExpr[String],
) -> @list.List[String?] raise {
  let hyps = match cl.onhyps {
    None => enum_hyps().map(x => Some(x))
    Some(l) =>
      l.map(h => {
        let ((occs, id), w) = h
        if !is_all_occurrences(occs) {
          @lib.user_err(
            @lib.str("This tactic does not support occurrences selection"),
          )
        }
        if w == InHypValueOnly {
          @lib.user_err(@lib.str("This tactic does not support body selection"))
        }
        Some(id)
      })
  }
  if cl.concl_occs == NoOccurrences {
    hyps
  } else if !is_all_occurrences(cl.concl_occs) {
    @lib.user_err(
      @lib.str("This tactic does not support occurrences selection"),
    )
  } else {
    hyps.prepend(None)
  }
}

///|
/// [concrete_clause_of]: from [clause] to [concrete_clause].
pub fn concrete_clause_of(
  enum_hyps : () -> @list.List[String] raise,
  cl : ClauseExpr[String],
) -> @list.List[ClauseAtom] raise {
  let hyps = match cl.onhyps {
    None => enum_hyps().map(id => OnHyp(id, AllOccurrences, InHyp))
    Some(l) =>
      l.map(h => {
        let ((occs, id), w) = h
        OnHyp(id, occs, w)
      })
  }
  if cl.concl_occs == NoOccurrences {
    hyps
  } else {
    hyps.prepend(OnConcl(cl.concl_occs))
  }
}

///|
fn out_arg(x : OrVar[Int32]) -> Int32 {
  match x {
    ArgVar(_) => abort("Anomaly: Unevaluated or_var variable.")
    ArgArg(x) => x
  }
}

///|
/// [occurrences_of_hyp]
pub fn occurrences_of_hyp(
  id : String,
  cls : ClauseExpr[String],
) -> (OccurrencesGen[Int32], HypLocationFlag) {
  fn hyp_occ(
    l : @list.List[((OccurrencesGen[OrVar[Int32]], String), HypLocationFlag)],
  ) -> (OccurrencesGen[Int32], HypLocationFlag) {
    match l {
      Empty => (NoOccurrences, InHyp)
      More(((occs, id2), hl), tail=_) if id == id2 =>
        (occurrences_map(l => l.map(out_arg), occs), hl)
      More(_, tail=l) => hyp_occ(l)
    }
  }

  match cls.onhyps {
    None => (AllOccurrences, InHyp)
    Some(l) => hyp_occ(l)
  }
}

///|
/// [occurrences_of_goal]
pub fn occurrences_of_goal(cls : ClauseExpr[String]) -> OccurrencesGen[Int32] {
  occurrences_map(l => l.map(out_arg), cls.concl_occs)
}

///|
/// [in_every_hyp]
pub fn in_every_hyp(cls : ClauseExpr[String]) -> Bool {
  cls.onhyps is None
}

///|
/// [clause_with_generic_occurrences]
pub fn[A] clause_with_generic_occurrences(cls : ClauseExpr[A]) -> Bool {
  let hyps = match cls.onhyps {
    None => true
    Some(hyps) =>
      hyps.all(h => {
        match h {
          ((AllOccurrences, _), _) => true
          _ => false
        }
      })
  }
  let concl = match cls.concl_occs {
    AtLeastOneOccurrence | AllOccurrences | NoOccurrences => true
    _ => false
  }
  hyps && concl
}

///|
/// [clause_with_generic_context_selection]
pub fn[A] clause_with_generic_context_selection(cls : ClauseExpr[A]) -> Bool {
  let hyps = match cls.onhyps {
    None => true
    Some(hyps) =>
      hyps.all(h => {
        match h {
          ((AllOccurrences, _), InHyp) => true
          _ => false
        }
      })
  }
  let concl = match cls.concl_occs {
    AtLeastOneOccurrence | AllOccurrences | NoOccurrences => true
    _ => false
  }
  hyps && concl
}
