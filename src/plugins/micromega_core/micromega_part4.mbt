// Port of plugins/micromega/micromega.ml (continued): the formula
// traversals [mapX], [foldA], [cons_id], [ids_of_formula],
// [collect_annot], [map_bformula] and the CNF conversion of Stdlib's
// [Tauto] ([cnf_tt] to [rxcnf]).
//
// Deviations:
// - The generic constants [cnf_tt] and [cnf_ff] are functions [cnf_tt()]
//   and [cnf_ff()] (a MoonBit top-level [let] cannot be generic).
// - [and_cnf] (OCaml: [let and_cnf = rev_append]) takes its two arguments.
// - Curried functions are uncurried; the recursive closures OCaml passes
//   ([fun x x0 x1 -> xcnf ... x x0 x1]) are lambdas. The ignored [kind]
//   arguments are kept (as [_k]).
// - Names: [mapX] is [map_x], [foldA] is [fold_a].

///|
/// [mapX]
pub fn[A1, A2, A3, A4] map_x(
  f : (Kind, A2) -> A2,
  _k : Kind,
  g : GFormula[A1, A2, A3, A4],
) -> GFormula[A1, A2, A3, A4] {
  match g {
    X(k0, x) => X(k0, f(k0, x))
    AND(k0, f1, f2) => AND(k0, map_x(f, k0, f1), map_x(f, k0, f2))
    OR(k0, f1, f2) => OR(k0, map_x(f, k0, f1), map_x(f, k0, f2))
    NOT(k0, f1) => NOT(k0, map_x(f, k0, f1))
    IMPL(k0, f1, o, f2) => IMPL(k0, map_x(f, k0, f1), o, map_x(f, k0, f2))
    IFF(k0, f1, f2) => IFF(k0, map_x(f, k0, f1), map_x(f, k0, f2))
    EQ(f1, f2) => EQ(map_x(f, IsBool, f1), map_x(f, IsBool, f2))
    x => x
  }
}

///|
/// [foldA]
pub fn[A1, A2, A3, A4, A5] fold_a(
  f : (A5, A3) -> A5,
  _k : Kind,
  f0 : GFormula[A1, A2, A3, A4],
  acc : A5,
) -> A5 {
  match f0 {
    A(_, _, an) => f(acc, an)
    AND(k0, f1, f2) => fold_a(f, k0, f1, fold_a(f, k0, f2, acc))
    OR(k0, f1, f2) => fold_a(f, k0, f1, fold_a(f, k0, f2, acc))
    NOT(k0, f1) => fold_a(f, k0, f1, acc)
    IMPL(k0, f1, _, f2) => fold_a(f, k0, f1, fold_a(f, k0, f2, acc))
    IFF(k0, f1, f2) => fold_a(f, k0, f1, fold_a(f, k0, f2, acc))
    EQ(f1, f2) => fold_a(f, IsBool, f1, fold_a(f, IsBool, f2, acc))
    _ => acc
  }
}

///|
/// [cons_id]
pub fn[A1] cons_id(id : A1?, l : @list.List[A1]) -> @list.List[A1] {
  match id {
    Some(id0) => @list.List::cons(id0, l)
    None => l
  }
}

///|
/// [ids_of_formula]
pub fn[A1, A2, A3, A4] ids_of_formula(
  _k : Kind,
  f : GFormula[A1, A2, A3, A4],
) -> @list.List[A4] {
  match f {
    IMPL(k0, _, id, f_) => cons_id(id, ids_of_formula(k0, f_))
    _ => @list.List([])
  }
}

///|
/// [collect_annot]
pub fn[A1, A2, A3, A4] collect_annot(
  _k : Kind,
  f : GFormula[A1, A2, A3, A4],
) -> @list.List[A3] {
  match f {
    A(_, _, a) => @list.List::cons(a, @list.List([]))
    AND(k0, f1, f2) => app(collect_annot(k0, f1), collect_annot(k0, f2))
    OR(k0, f1, f2) => app(collect_annot(k0, f1), collect_annot(k0, f2))
    NOT(k0, f0) => collect_annot(k0, f0)
    IMPL(k0, f1, _, f2) => app(collect_annot(k0, f1), collect_annot(k0, f2))
    IFF(k0, f1, f2) => app(collect_annot(k0, f1), collect_annot(k0, f2))
    EQ(f1, f2) => app(collect_annot(IsBool, f1), collect_annot(IsBool, f2))
    _ => @list.List([])
  }
}

///|
/// [map_bformula]
pub fn[A1, A2, A3, A4, A5] map_bformula(
  _k : Kind,
  fct : (A1) -> A2,
  f : GFormula[A1, A3, A4, A5],
) -> GFormula[A2, A3, A4, A5] {
  match f {
    TT(k) => TT(k)
    FF(k) => FF(k)
    X(k, p) => X(k, p)
    A(k, a, t0) => A(k, fct(a), t0)
    AND(k0, f1, f2) =>
      AND(k0, map_bformula(k0, fct, f1), map_bformula(k0, fct, f2))
    OR(k0, f1, f2) =>
      OR(k0, map_bformula(k0, fct, f1), map_bformula(k0, fct, f2))
    NOT(k0, f0) => NOT(k0, map_bformula(k0, fct, f0))
    IMPL(k0, f1, a, f2) =>
      IMPL(k0, map_bformula(k0, fct, f1), a, map_bformula(k0, fct, f2))
    IFF(k0, f1, f2) =>
      IFF(k0, map_bformula(k0, fct, f1), map_bformula(k0, fct, f2))
    EQ(f1, f2) =>
      EQ(map_bformula(IsBool, fct, f1), map_bformula(IsBool, fct, f2))
  }
}

///|
/// [cnf_tt]
pub fn[A1, A2] cnf_tt() -> Cnf[A1, A2] {
  @list.List([])
}

///|
/// [cnf_ff]
pub fn[A1, A2] cnf_ff() -> Cnf[A1, A2] {
  @list.List::cons(@list.List([]), @list.List([]))
}

///|
/// [add_term]
pub fn[A1, A2] add_term(
  unsat : (A1) -> Bool,
  deduce : (A1, A1) -> A1?,
  t0 : (A1, A2),
  cl : Clause[A1, A2],
) -> Clause[A1, A2]? {
  match cl {
    @list.Empty =>
      match deduce(fst(t0), fst(t0)) {
        Some(u) =>
          if unsat(u) {
            None
          } else {
            Some(@list.List::cons(t0, @list.List([])))
          }
        None => Some(@list.List::cons(t0, @list.List([])))
      }
    @list.More(t_, tail=cl0) =>
      match deduce(fst(t0), fst(t_)) {
        Some(u) =>
          if unsat(u) {
            None
          } else {
            match add_term(unsat, deduce, t0, cl0) {
              Some(cl_) => Some(@list.List::cons(t_, cl_))
              None => None
            }
          }
        None =>
          match add_term(unsat, deduce, t0, cl0) {
            Some(cl_) => Some(@list.List::cons(t_, cl_))
            None => None
          }
      }
  }
}

///|
/// [or_clause]
pub fn[A1, A2] or_clause(
  unsat : (A1) -> Bool,
  deduce : (A1, A1) -> A1?,
  cl1 : Clause[A1, A2],
  cl2 : Clause[A1, A2],
) -> Clause[A1, A2]? {
  match cl1 {
    @list.Empty => Some(cl2)
    @list.More(t0, tail=cl) =>
      match add_term(unsat, deduce, t0, cl2) {
        Some(cl_) => or_clause(unsat, deduce, cl, cl_)
        None => None
      }
  }
}

///|
/// [xor_clause_cnf]
pub fn[A1, A2] xor_clause_cnf(
  unsat : (A1) -> Bool,
  deduce : (A1, A1) -> A1?,
  t0 : Clause[A1, A2],
  f : Cnf[A1, A2],
) -> Cnf[A1, A2] {
  fold_left(
    (acc, e) => {
      match or_clause(unsat, deduce, t0, e) {
        Some(cl) => @list.List::cons(cl, acc)
        None => acc
      }
    },
    f,
    @list.List([]),
  )
}

///|
/// [or_clause_cnf]
pub fn[A1, A2] or_clause_cnf(
  unsat : (A1) -> Bool,
  deduce : (A1, A1) -> A1?,
  t0 : Clause[A1, A2],
  f : Cnf[A1, A2],
) -> Cnf[A1, A2] {
  match t0 {
    @list.Empty => f
    @list.More(_, tail=_) => xor_clause_cnf(unsat, deduce, t0, f)
  }
}

///|
/// [or_cnf]
pub fn[A1, A2] or_cnf(
  unsat : (A1) -> Bool,
  deduce : (A1, A1) -> A1?,
  f : Cnf[A1, A2],
  f_ : Cnf[A1, A2],
) -> Cnf[A1, A2] {
  match f {
    @list.Empty => cnf_tt()
    @list.More(e, tail=rst) =>
      rev_append(
        or_cnf(unsat, deduce, rst, f_),
        or_clause_cnf(unsat, deduce, e, f_),
      )
  }
}

///|
/// [and_cnf] ([rev_append])
pub fn[A1, A2] and_cnf(f1 : Cnf[A1, A2], f2 : Cnf[A1, A2]) -> Cnf[A1, A2] {
  rev_append(f1, f2)
}

///|
/// [is_cnf_tt]
pub fn[A1, A2] is_cnf_tt(c : Cnf[A1, A2]) -> Bool {
  match c {
    @list.Empty => true
    @list.More(_, tail=_) => false
  }
}

///|
/// [is_cnf_ff]
pub fn[A1, A2] is_cnf_ff(c : Cnf[A1, A2]) -> Bool {
  match c {
    @list.Empty => false
    @list.More(c0, tail=l) =>
      match c0 {
        @list.Empty =>
          match l {
            @list.Empty => true
            @list.More(_, tail=_) => false
          }
        @list.More(_, tail=_) => false
      }
  }
}

///|
/// [and_cnf_opt]
pub fn[A1, A2] and_cnf_opt(f1 : Cnf[A1, A2], f2 : Cnf[A1, A2]) -> Cnf[A1, A2] {
  if (if is_cnf_ff(f1) { true } else { is_cnf_ff(f2) }) {
    cnf_ff()
  } else if is_cnf_tt(f2) {
    f1
  } else {
    and_cnf(f1, f2)
  }
}

///|
/// [or_cnf_opt]
pub fn[A1, A2] or_cnf_opt(
  unsat : (A1) -> Bool,
  deduce : (A1, A1) -> A1?,
  f1 : Cnf[A1, A2],
  f2 : Cnf[A1, A2],
) -> Cnf[A1, A2] {
  if (if is_cnf_tt(f1) { true } else { is_cnf_tt(f2) }) {
    cnf_tt()
  } else if is_cnf_ff(f2) {
    f1
  } else {
    or_cnf(unsat, deduce, f1, f2)
  }
}

///|
/// [mk_and]
pub fn[A1, A2, A3, A4, A5] mk_and(
  unsat : (A2) -> Bool,
  deduce : (A2, A2) -> A2?,
  rEC : (Bool, Kind, TFormula[A1, A3, A4, A5]) -> Cnf[A2, A3],
  k : Kind,
  pol0 : Bool,
  f1 : TFormula[A1, A3, A4, A5],
  f2 : TFormula[A1, A3, A4, A5],
) -> Cnf[A2, A3] {
  if pol0 {
    and_cnf_opt(rEC(pol0, k, f1), rEC(pol0, k, f2))
  } else {
    or_cnf_opt(unsat, deduce, rEC(pol0, k, f1), rEC(pol0, k, f2))
  }
}

///|
/// [mk_or]
pub fn[A1, A2, A3, A4, A5] mk_or(
  unsat : (A2) -> Bool,
  deduce : (A2, A2) -> A2?,
  rEC : (Bool, Kind, TFormula[A1, A3, A4, A5]) -> Cnf[A2, A3],
  k : Kind,
  pol0 : Bool,
  f1 : TFormula[A1, A3, A4, A5],
  f2 : TFormula[A1, A3, A4, A5],
) -> Cnf[A2, A3] {
  if pol0 {
    or_cnf_opt(unsat, deduce, rEC(pol0, k, f1), rEC(pol0, k, f2))
  } else {
    and_cnf_opt(rEC(pol0, k, f1), rEC(pol0, k, f2))
  }
}

///|
/// [mk_impl]
pub fn[A1, A2, A3, A4, A5] mk_impl(
  unsat : (A2) -> Bool,
  deduce : (A2, A2) -> A2?,
  rEC : (Bool, Kind, TFormula[A1, A3, A4, A5]) -> Cnf[A2, A3],
  k : Kind,
  pol0 : Bool,
  f1 : TFormula[A1, A3, A4, A5],
  f2 : TFormula[A1, A3, A4, A5],
) -> Cnf[A2, A3] {
  if pol0 {
    or_cnf_opt(unsat, deduce, rEC(negb(pol0), k, f1), rEC(pol0, k, f2))
  } else {
    and_cnf_opt(rEC(negb(pol0), k, f1), rEC(pol0, k, f2))
  }
}

///|
/// [mk_iff]
pub fn[A1, A2, A3, A4, A5] mk_iff(
  unsat : (A2) -> Bool,
  deduce : (A2, A2) -> A2?,
  rEC : (Bool, Kind, TFormula[A1, A3, A4, A5]) -> Cnf[A2, A3],
  k : Kind,
  pol0 : Bool,
  f1 : TFormula[A1, A3, A4, A5],
  f2 : TFormula[A1, A3, A4, A5],
) -> Cnf[A2, A3] {
  or_cnf_opt(
    unsat,
    deduce,
    and_cnf_opt(rEC(negb(pol0), k, f1), rEC(false, k, f2)),
    and_cnf_opt(rEC(pol0, k, f1), rEC(true, k, f2)),
  )
}

///|
/// [is_bool]
pub fn[A1, A2, A3, A4] is_bool(
  _k : Kind,
  f : TFormula[A1, A2, A3, A4],
) -> Bool? {
  match f {
    TT(_) => Some(true)
    FF(_) => Some(false)
    _ => None
  }
}

///|
/// [xcnf]
pub fn[A1, A2, A3, A4, A5] xcnf(
  unsat : (A2) -> Bool,
  deduce : (A2, A2) -> A2?,
  normalise1 : (A1, A3) -> Cnf[A2, A3],
  negate0 : (A1, A3) -> Cnf[A2, A3],
  pol0 : Bool,
  _k : Kind,
  f : TFormula[A1, A3, A4, A5],
) -> Cnf[A2, A3] {
  match f {
    TT(_) => if pol0 { cnf_tt() } else { cnf_ff() }
    FF(_) => if pol0 { cnf_ff() } else { cnf_tt() }
    X(_, _) => cnf_ff()
    A(_, x, t0) => if pol0 { normalise1(x, t0) } else { negate0(x, t0) }
    AND(k0, e1, e2) =>
      mk_and(
        unsat,
        deduce,
        (x, x0, x1) => xcnf(unsat, deduce, normalise1, negate0, x, x0, x1),
        k0,
        pol0,
        e1,
        e2,
      )
    OR(k0, e1, e2) =>
      mk_or(
        unsat,
        deduce,
        (x, x0, x1) => xcnf(unsat, deduce, normalise1, negate0, x, x0, x1),
        k0,
        pol0,
        e1,
        e2,
      )
    NOT(k0, e) => xcnf(unsat, deduce, normalise1, negate0, negb(pol0), k0, e)
    IMPL(k0, e1, _, e2) =>
      mk_impl(
        unsat,
        deduce,
        (x, x0, x1) => xcnf(unsat, deduce, normalise1, negate0, x, x0, x1),
        k0,
        pol0,
        e1,
        e2,
      )
    IFF(k0, e1, e2) =>
      match is_bool(k0, e2) {
        Some(isb) =>
          xcnf(
            unsat,
            deduce,
            normalise1,
            negate0,
            if isb {
              pol0
            } else {
              negb(pol0)
            },
            k0,
            e1,
          )
        None =>
          mk_iff(
            unsat,
            deduce,
            (x, x0, x1) => xcnf(unsat, deduce, normalise1, negate0, x, x0, x1),
            k0,
            pol0,
            e1,
            e2,
          )
      }
    EQ(e1, e2) =>
      match is_bool(IsBool, e2) {
        Some(isb) =>
          xcnf(
            unsat,
            deduce,
            normalise1,
            negate0,
            if isb {
              pol0
            } else {
              negb(pol0)
            },
            IsBool,
            e1,
          )
        None =>
          mk_iff(
            unsat,
            deduce,
            (x, x0, x1) => xcnf(unsat, deduce, normalise1, negate0, x, x0, x1),
            IsBool,
            pol0,
            e1,
            e2,
          )
      }
  }
}

///|
/// [radd_term]
pub fn[A1, A2] radd_term(
  unsat : (A1) -> Bool,
  deduce : (A1, A1) -> A1?,
  t0 : (A1, A2),
  cl : Clause[A1, A2],
) -> Sum[Clause[A1, A2], Trace[A2]] {
  match cl {
    @list.Empty =>
      match deduce(fst(t0), fst(t0)) {
        Some(u) =>
          if unsat(u) {
            Inr(Push(snd(t0), Null))
          } else {
            Inl(@list.List::cons(t0, @list.List([])))
          }
        None => Inl(@list.List::cons(t0, @list.List([])))
      }
    @list.More(t_, tail=cl0) =>
      match deduce(fst(t0), fst(t_)) {
        Some(u) =>
          if unsat(u) {
            Inr(Push(snd(t0), Push(snd(t_), Null)))
          } else {
            match radd_term(unsat, deduce, t0, cl0) {
              Inl(cl_) => Inl(@list.List::cons(t_, cl_))
              Inr(l) => Inr(l)
            }
          }
        None =>
          match radd_term(unsat, deduce, t0, cl0) {
            Inl(cl_) => Inl(@list.List::cons(t_, cl_))
            Inr(l) => Inr(l)
          }
      }
  }
}

///|
/// [ror_clause]
pub fn[A1, A2] ror_clause(
  unsat : (A1) -> Bool,
  deduce : (A1, A1) -> A1?,
  cl1 : @list.List[(A1, A2)],
  cl2 : Clause[A1, A2],
) -> Sum[Clause[A1, A2], Trace[A2]] {
  match cl1 {
    @list.Empty => Inl(cl2)
    @list.More(t0, tail=cl) =>
      match radd_term(unsat, deduce, t0, cl2) {
        Inl(cl_) => ror_clause(unsat, deduce, cl, cl_)
        Inr(l) => Inr(l)
      }
  }
}

///|
/// [xror_clause_cnf]
pub fn[A1, A2] xror_clause_cnf(
  unsat : (A1) -> Bool,
  deduce : (A1, A1) -> A1?,
  t0 : @list.List[(A1, A2)],
  f : @list.List[Clause[A1, A2]],
) -> (@list.List[Clause[A1, A2]], Trace[A2]) {
  fold_left(
    (pat, e) => {
      let (acc, tg) = pat
      match ror_clause(unsat, deduce, t0, e) {
        Inl(cl) => (@list.List::cons(cl, acc), tg)
        Inr(l) => (acc, Merge(tg, l))
      }
    },
    f,
    (@list.List([]), Null),
  )
}

///|
/// [ror_clause_cnf]
pub fn[A1, A2] ror_clause_cnf(
  unsat : (A1) -> Bool,
  deduce : (A1, A1) -> A1?,
  t0 : @list.List[(A1, A2)],
  f : @list.List[Clause[A1, A2]],
) -> (@list.List[Clause[A1, A2]], Trace[A2]) {
  match t0 {
    @list.Empty => (f, Null)
    @list.More(_, tail=_) => xror_clause_cnf(unsat, deduce, t0, f)
  }
}

///|
/// [ror_cnf]
pub fn[A1, A2] ror_cnf(
  unsat : (A1) -> Bool,
  deduce : (A1, A1) -> A1?,
  f : @list.List[Clause[A1, A2]],
  f_ : @list.List[Clause[A1, A2]],
) -> (Cnf[A1, A2], Trace[A2]) {
  match f {
    @list.Empty => (cnf_tt(), Null)
    @list.More(e, tail=rst) => {
      let (rst_f_, t0) = ror_cnf(unsat, deduce, rst, f_)
      let (e_f_, t_) = ror_clause_cnf(unsat, deduce, e, f_)
      (rev_append(rst_f_, e_f_), Merge(t0, t_))
    }
  }
}

///|
/// [ror_cnf_opt]
pub fn[A1, A2] ror_cnf_opt(
  unsat : (A1) -> Bool,
  deduce : (A1, A1) -> A1?,
  f1 : Cnf[A1, A2],
  f2 : Cnf[A1, A2],
) -> (Cnf[A1, A2], Trace[A2]) {
  if is_cnf_tt(f1) {
    (cnf_tt(), Null)
  } else if is_cnf_tt(f2) {
    (cnf_tt(), Null)
  } else if is_cnf_ff(f2) {
    (f1, Null)
  } else {
    ror_cnf(unsat, deduce, f1, f2)
  }
}

///|
/// [ratom]
pub fn[A1, A2] ratom(c : Cnf[A1, A2], a : A2) -> (Cnf[A1, A2], Trace[A2]) {
  if (if is_cnf_ff(c) { true } else { is_cnf_tt(c) }) {
    (c, Push(a, Null))
  } else {
    (c, Null)
  }
}

///|
/// [rxcnf_and]
pub fn[A1, A2, A3, A4, A5] rxcnf_and(
  unsat : (A2) -> Bool,
  deduce : (A2, A2) -> A2?,
  rXCNF : (Bool, Kind, TFormula[A1, A3, A4, A5]) -> (Cnf[A2, A3], Trace[A3]),
  polarity : Bool,
  k : Kind,
  e1 : TFormula[A1, A3, A4, A5],
  e2 : TFormula[A1, A3, A4, A5],
) -> (Cnf[A2, A3], Trace[A3]) {
  let (e3, t1) = rXCNF(polarity, k, e1)
  let (e4, t2) = rXCNF(polarity, k, e2)
  if polarity {
    (and_cnf_opt(e3, e4), Merge(t1, t2))
  } else {
    let (f_, t_) = ror_cnf_opt(unsat, deduce, e3, e4)
    (f_, Merge(t1, Merge(t2, t_)))
  }
}

///|
/// [rxcnf_or]
pub fn[A1, A2, A3, A4, A5] rxcnf_or(
  unsat : (A2) -> Bool,
  deduce : (A2, A2) -> A2?,
  rXCNF : (Bool, Kind, TFormula[A1, A3, A4, A5]) -> (Cnf[A2, A3], Trace[A3]),
  polarity : Bool,
  k : Kind,
  e1 : TFormula[A1, A3, A4, A5],
  e2 : TFormula[A1, A3, A4, A5],
) -> (Cnf[A2, A3], Trace[A3]) {
  let (e3, t1) = rXCNF(polarity, k, e1)
  let (e4, t2) = rXCNF(polarity, k, e2)
  if polarity {
    let (f_, t_) = ror_cnf_opt(unsat, deduce, e3, e4)
    (f_, Merge(t1, Merge(t2, t_)))
  } else {
    (and_cnf_opt(e3, e4), Merge(t1, t2))
  }
}

///|
/// [rxcnf_impl]
pub fn[A1, A2, A3, A4, A5] rxcnf_impl(
  unsat : (A2) -> Bool,
  deduce : (A2, A2) -> A2?,
  rXCNF : (Bool, Kind, TFormula[A1, A3, A4, A5]) -> (Cnf[A2, A3], Trace[A3]),
  polarity : Bool,
  k : Kind,
  e1 : TFormula[A1, A3, A4, A5],
  e2 : TFormula[A1, A3, A4, A5],
) -> (Cnf[A2, A3], Trace[A3]) {
  let (e3, t1) = rXCNF(negb(polarity), k, e1)
  if polarity {
    if is_cnf_tt(e3) {
      (e3, t1)
    } else if is_cnf_ff(e3) {
      rXCNF(polarity, k, e2)
    } else {
      let (e4, t2) = rXCNF(polarity, k, e2)
      let (f_, t_) = ror_cnf_opt(unsat, deduce, e3, e4)
      (f_, Merge(t1, Merge(t2, t_)))
    }
  } else {
    let (e4, t2) = rXCNF(polarity, k, e2)
    (and_cnf_opt(e3, e4), Merge(t1, t2))
  }
}

///|
/// [rxcnf_iff]
pub fn[A1, A2, A3, A4, A5] rxcnf_iff(
  unsat : (A2) -> Bool,
  deduce : (A2, A2) -> A2?,
  rXCNF : (Bool, Kind, TFormula[A1, A3, A4, A5]) -> (Cnf[A2, A3], Trace[A3]),
  polarity : Bool,
  k : Kind,
  e1 : TFormula[A1, A3, A4, A5],
  e2 : TFormula[A1, A3, A4, A5],
) -> (Cnf[A2, A3], Trace[A3]) {
  let (c1, t1) = rXCNF(negb(polarity), k, e1)
  let (c2, t2) = rXCNF(false, k, e2)
  let (c3, t3) = rXCNF(polarity, k, e1)
  let (c4, t4) = rXCNF(true, k, e2)
  let (f_, t_) = ror_cnf_opt(
    unsat,
    deduce,
    and_cnf_opt(c1, c2),
    and_cnf_opt(c3, c4),
  )
  (f_, Merge(t1, Merge(t2, Merge(t3, Merge(t4, t_)))))
}

///|
/// [rxcnf]
pub fn[A1, A2, A3, A4, A5] rxcnf(
  unsat : (A2) -> Bool,
  deduce : (A2, A2) -> A2?,
  normalise1 : (A1, A3) -> Cnf[A2, A3],
  negate0 : (A1, A3) -> Cnf[A2, A3],
  polarity : Bool,
  _k : Kind,
  f : TFormula[A1, A3, A4, A5],
) -> (Cnf[A2, A3], Trace[A3]) {
  match f {
    TT(_) => if polarity { (cnf_tt(), Null) } else { (cnf_ff(), Null) }
    FF(_) => if polarity { (cnf_ff(), Null) } else { (cnf_tt(), Null) }
    X(_, _) => (cnf_ff(), Null)
    A(_, x, t0) =>
      ratom(if polarity { normalise1(x, t0) } else { negate0(x, t0) }, t0)
    AND(k0, e1, e2) =>
      rxcnf_and(
        unsat,
        deduce,
        (x, x0, x1) => rxcnf(unsat, deduce, normalise1, negate0, x, x0, x1),
        polarity,
        k0,
        e1,
        e2,
      )
    OR(k0, e1, e2) =>
      rxcnf_or(
        unsat,
        deduce,
        (x, x0, x1) => rxcnf(unsat, deduce, normalise1, negate0, x, x0, x1),
        polarity,
        k0,
        e1,
        e2,
      )
    NOT(k0, e) =>
      rxcnf(unsat, deduce, normalise1, negate0, negb(polarity), k0, e)
    IMPL(k0, e1, _, e2) =>
      rxcnf_impl(
        unsat,
        deduce,
        (x, x0, x1) => rxcnf(unsat, deduce, normalise1, negate0, x, x0, x1),
        polarity,
        k0,
        e1,
        e2,
      )
    IFF(k0, e1, e2) =>
      rxcnf_iff(
        unsat,
        deduce,
        (x, x0, x1) => rxcnf(unsat, deduce, normalise1, negate0, x, x0, x1),
        polarity,
        k0,
        e1,
        e2,
      )
    EQ(e1, e2) =>
      rxcnf_iff(
        unsat,
        deduce,
        (x, x0, x1) => rxcnf(unsat, deduce, normalise1, negate0, x, x0, x1),
        polarity,
        IsBool,
        e1,
        e2,
      )
  }
}
