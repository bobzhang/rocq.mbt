// Port of plugins/micromega/simplex.ml (+ simplex.mli): the simplex
// algorithm over the rationals ([find_point], [find_unsat_certificate])
// and the integer solver of lia (cutting planes, splits and variable
// elimination: [integer_solver]).
//
// Deviations:
// - The public functions are methods of the namespace [Simplex]
//   ([Simplex.find_point] is [Simplex::find_point]); [profile_info] is the
//   struct [ProfileInfo]. The other module-level items carry the prefix
//   [simplex_] (types: [SimplexRestricted] for [Restricted.t],
//   [SimplexResult] for [result], [SimplexPivot] for [pivot],
//   [SimplexCertificate] for [certificate], [SimplexSum] for [sum],
//   [SimplexHit] for [hitkind]; [PrfEnv] is [SimplexPrfEnv]). The
//   constructors keep their names ([SimplexPivot::Done],
//   [SimplexCertificate::Unsat] are qualified where needed).
// - [Simplex.simplex]'s result type [Opt of tableau * result] is a pair.
// - The profiling counters ([profile_info], [nb_pivot]) are module-level
//   references, as upstream. The rocq-micromega-plugin package
//   (src/plugins/micromega_plugin) reuses this module instead of linking
//   its own copy, as upstream does: [profile_info] (read and reset by
//   "Show Lia Profile") is therefore the content of the reference that
//   [simplex_profile_info] designates, which the plugin replaces by its own
//   while its provers run ([Simplex::with_profile_info]; not upstream).
//   [nb_pivot], reset by every [integer_solver], needs no copy.
// - [failwith] is [Failure]; [IMap.find]'s and [ISet.max_elt]'s
//   [Not_found] is [@clib.NotFound]; [Invalid_argument "find_pivot"] is
//   [@clib.InvalidArgument]. The functions that can raise them are
//   [raise].
// - The debug output (guarded by [debug = false]) is ported; the cycling
//   detection of [simplex] (debug only) keeps the bases visited in an
//   array instead of a [Set.Make] of [IMap.compare (fun _ _ -> 0)]
//   (membership by equality of the key lists, the same test); [%f] prints
//   the double with MoonBit's [Double::to_string].
// - The commented-out SMT printers of upstream are not ported.

///|
/// [type ('a, 'b) sum]
priv enum SimplexSum[A, B] {
  Inl(A)
  Inr(B)
}

///|
/// [debug]
let simplex_debug : Bool = false

///|
/// [profile_info] (exploiting profiling information): the reference of
/// the plugin whose provers are running (see the header)
let simplex_profile_info : Ref[Ref[@list.List[(Bool, Int32)]]] = {
  val: { val: @list.List([]), },
}

///|
/// A fresh [profile_info] (not upstream: for the copies of this module, see
/// the header).
pub fn Simplex::new_profile_info() -> Ref[@list.List[(Bool, Int32)]] {
  { val: @list.List([]), }
}

///|
/// [f ()] with [p] as [profile_info] (not upstream: see the header).
pub fn[T] Simplex::with_profile_info(
  p : Ref[@list.List[(Bool, Int32)]],
  f : () -> T raise,
) -> T raise {
  let saved = simplex_profile_info.val
  simplex_profile_info.val = p
  defer {
    simplex_profile_info.val = saved
  }
  f()
}

///|
/// [nb_pivot]
let simplex_nb_pivot : Ref[Int32] = { val: 0, }

///|
/// [Simplex.profile_info]
#derive(Eq, Debug)
pub(all) struct ProfileInfo {
  number_of_successes : Int32
  number_of_failures : Int32
  success_pivots : Int32
  failure_pivots : Int32
  average_pivots : Int32
  maximum_pivots : Int32
}

///|
/// [Simplex]
pub enum Simplex {}

///|
/// [Simplex.get_profile_info ()] (resets the profiling information)
pub fn Simplex::get_profile_info() -> ProfileInfo {
  let init_profile : ProfileInfo = {
    number_of_successes: 0,
    number_of_failures: 0,
    success_pivots: 0,
    failure_pivots: 0,
    average_pivots: 0,
    maximum_pivots: 0,
  }
  let update_profile = (p : ProfileInfo, bi : (Bool, Int32)) => {
    let (b, i) = bi
    {
      number_of_successes: p.number_of_successes + (if b { 1 } else { 0 }),
      number_of_failures: p.number_of_failures + (if b { 0 } else { 1 }),
      success_pivots: p.success_pivots + (if b { i } else { 0 }),
      failure_pivots: p.failure_pivots + (if b { 0 } else { i }),
      average_pivots: p.average_pivots + 1, // number of proofs
      maximum_pivots: if p.maximum_pivots >= i {
        p.maximum_pivots
      } else {
        i
      },
    }
  }
  let p = simplex_profile_info.val.val.fold(init=init_profile, update_profile)
  simplex_profile_info.val.val = @list.List([])
  {
    ..p,
    average_pivots: if p.average_pivots == 0 {
      0 // Division_by_zero
    } else {
      (p.success_pivots + p.failure_pivots) / p.average_pivots
    },
  }
}

///|
/// [type tableau = Vect.t IMap.t]: mapping basic variables to their
/// equation.
pub type SimplexTableau = @sorted_map.SortedMap[Int32, Vect]

///|
/// [Restricted.t]
priv struct SimplexRestricted {
  base : Int32 // All variables above [base] are restricted
  exc : Int32? // Except [exc] which is currently optimised
}

///|
/// [Restricted.pp] (as upstream, [Some x] prints [base])
fn SimplexRestricted::pp(o : StringBuilder, r : SimplexRestricted) -> Unit {
  o.write_string(">= ")
  LinPoly::pp_var(o, r.base)
  o.write_string(" ")
  match r.exc {
    None => o.write_string("-")
    Some(_) => {
      o.write_string("-")
      LinPoly::pp_var(o, r.base)
    }
  }
}

///|
/// [Restricted.is_exception]
fn SimplexRestricted::is_exception(x : Int32, r : SimplexRestricted) -> Bool {
  match r.exc {
    None => false
    Some(xp) => x == xp
  }
}

///|
/// [Restricted.restrict]
fn SimplexRestricted::restrict(
  x : Int32,
  rst : SimplexRestricted,
) -> SimplexRestricted raise Failure {
  if SimplexRestricted::is_exception(x, rst) {
    { base: rst.base, exc: None, }
  } else {
    raise Failure("Cannot restrict \{x}")
  }
}

///|
/// [Restricted.is_restricted]
fn SimplexRestricted::is_restricted(x : Int32, r0 : SimplexRestricted) -> Bool {
  x >= r0.base && !SimplexRestricted::is_exception(x, r0)
}

///|
/// [Restricted.make]
fn SimplexRestricted::make(x : Int32) -> SimplexRestricted {
  { base: x, exc: None, }
}

///|
/// [Restricted.set_exc]
fn SimplexRestricted::set_exc(
  x : Int32,
  rst : SimplexRestricted,
) -> SimplexRestricted {
  { base: rst.base, exc: Some(x), }
}

///|
/// [Restricted.fold]
fn[A, B] SimplexRestricted::fold(
  rst : SimplexRestricted,
  f : (Int32, A, B) -> B raise?,
  m : @sorted_map.SortedMap[Int32, A],
  acc : B,
) -> B raise? {
  @micromega_core.imap_from(rst.base, m).fold(init=acc, (acc, k, v) => {
    if SimplexRestricted::is_exception(k, rst) {
      acc
    } else {
      f(k, v, acc)
    }
  })
}

///|
/// [pp_row]
fn simplex_pp_row(o : StringBuilder, v : Vect) -> Unit {
  LinPoly::pp(o, v)
}

///|
/// [output_tableau]
fn simplex_output_tableau(o : StringBuilder, t : SimplexTableau) -> Unit {
  t.each((k, v) => {
    LinPoly::pp_var(o, k)
    o.write_string(" = ")
    simplex_pp_row(o, v)
    o.write_string("\n")
  })
}

///|
/// [output_env]
fn simplex_output_env(
  o : StringBuilder,
  t : @sorted_map.SortedMap[Int32, WithProof],
) -> Unit raise @clib.NotFound {
  t.each((k, v) => {
    o.write_string("\{k} : ")
    WithProof::output(o, v)
    o.write_string("\n")
  })
}

///|
/// [output_vars]
fn[A] simplex_output_vars(
  o : StringBuilder,
  m : @sorted_map.SortedMap[Int32, A],
) -> Unit {
  m.each((k, _) => {
    LinPoly::pp_var(o, k)
    o.write_string(" ")
  })
}

///|
/// [unfeasible rst tbl]: the restricted basic variables whose value is
/// negative
fn simplex_unfeasible(
  rst : SimplexRestricted,
  tbl : SimplexTableau,
) -> @sorted_map.SortedMap[Int32, Unit] {
  SimplexRestricted::fold(
    rst,
    (k, v, m) => {
      if Vect::get_cst(v).geq(@zarith.Q::zero()) {
        m
      } else {
        m.insert(k, ())
      }
    },
    tbl,
    @sorted_map.SortedMap::empty(),
  )
}

///|
/// [is_feasible]
fn simplex_is_feasible(rst : SimplexRestricted, tb : SimplexTableau) -> Bool {
  simplex_unfeasible(rst, tb).is_empty()
}

///|
/// [is_maximised_vect rst v]
fn simplex_is_maximised_vect(rst : SimplexRestricted, v : Vect) -> Bool {
  Vect::for_all(
    (xi, ai) => {
      if ai.gt(@zarith.Q::zero()) {
        false
      } else {
        SimplexRestricted::is_restricted(xi, rst)
      }
    },
    v,
  )
}

///|
/// [is_maximised rst v]: [None] if the variable is not maximised, [Some v]
/// where v is the maximal value
fn simplex_is_maximised(rst : SimplexRestricted, v : Vect) -> @zarith.Q? {
  let (vl, v) = Vect::decomp_cst(v)
  if simplex_is_maximised_vect(rst, v) {
    Some(vl)
  } else {
    None
  }
}

///|
/// [result]
priv enum SimplexResult {
  Max(@zarith.Q) // Maximum is reached
  Ubnd(Int32) // Problem is unbounded
  Feas // Problem is feasible
}

///|
/// [pivot]
priv enum SimplexPivot {
  Done(SimplexResult)
  Pivot(Int32, Int32, @zarith.Q)
}

///|
/// [find_pivot_column rst r]: the entering variable
fn simplex_find_pivot_column(
  rst : SimplexRestricted,
  r : Vect,
) -> (Int32, Int32) raise Failure {
  match Vect::choose(r) {
    None => raise Failure("find_pivot_column")
    Some((xi, ai, rp)) =>
      if ai.lt(@zarith.Q::zero()) {
        if SimplexRestricted::is_restricted(xi, rst) {
          simplex_find_pivot_column(rst, rp) // ai.xi cannot be improved
        } else {
          (xi, -1) // r is not restricted, sign of ai does not matter
        }
      } else {
        // ai is positive, xi can be increased
        (xi, 1)
      }
  }
}

///|
/// [min_score]
fn simplex_min_score(
  s : (Int32, @zarith.Q)?,
  isc : (Int32, @zarith.Q),
) -> (Int32, @zarith.Q)? {
  let (i1, sc1) = isc
  match s {
    None => Some((i1, sc1))
    Some((i0, sc0)) =>
      if sc0.lt(sc1) {
        s
      } else if sc1.lt(sc0) {
        Some((i1, sc1))
      } else if i0 < i1 {
        s
      } else {
        Some((i1, sc1))
      }
  }
}

///|
/// [find_pivot_row rst tbl j sgn]: the leaving variable (smallest score)
fn simplex_find_pivot_row(
  rst : SimplexRestricted,
  tbl : SimplexTableau,
  j : Int32,
  sgn : Int32,
) -> (Int32, @zarith.Q)? {
  SimplexRestricted::fold(
    rst,
    (ip, v, res) => {
      let aij = Vect::get(j, v)
      if (@zarith.Q::of_int(sgn) * aij).lt(@zarith.Q::zero()) {
        // This would improve
        let scorep = (Vect::get_cst(v) / aij).abs()
        simplex_min_score(res, (ip, scorep))
      } else {
        res
      }
    },
    tbl,
    None,
  )
}

///|
/// [safe_find err x t]
fn simplex_safe_find(
  err : String,
  x : Int32,
  t : SimplexTableau,
) -> Vect raise Failure {
  match t.get(x) {
    Some(v) => v
    None => {
      if simplex_debug {
        vect_printf(
          "safe_find \{err} x\{x} " +
          vect_sprint(simplex_output_tableau, t) +
          "\n",
        )
      }
      raise Failure(err)
    }
  }
}

///|
/// [find_pivot vr rst tbl] aims at improving the objective function of the
/// basic variable vr
fn simplex_find_pivot(
  vr : Int32,
  rst : SimplexRestricted,
  tbl : SimplexTableau,
) -> SimplexPivot raise Failure {
  // Get the objective of the basic variable vr
  let v = simplex_safe_find("find_pivot", vr, tbl)
  match simplex_is_maximised(rst, v) {
    Some(mx) => Done(Max(mx)) // Maximum is reached; we are done
    None => {
      // Extract the vector
      let (_, v) = Vect::decomp_cst(v)
      let (jp, sgn) = simplex_find_pivot_column(rst, v)
      match simplex_find_pivot_row(rst, tbl.remove(vr), jp, sgn) {
        None => Done(Ubnd(jp))
        Some((ip, sc)) => Pivot(ip, jp, sc)
      }
    }
  }
}

///|
/// [solve_column c r e]: c = (r - e')/ai where r = ai.c + e'
fn simplex_solve_column(c : Int32, r : Int32, e : Vect) -> Vect raise Failure {
  let a = Vect::get(c, e)
  if a.equal(@zarith.Q::zero()) {
    raise Failure("Cannot solve column")
  } else {
    let ap = @zarith.Q::minus_one() / a
    Vect::mul(
      ap,
      Vect::set(r, @zarith.Q::minus_one(), Vect::set(c, @zarith.Q::zero(), e)),
    )
  }
}

///|
/// [pivot_row row c e]: g.e+r' where row = g.c + r'
fn simplex_pivot_row(row : Vect, c : Int32, e : Vect) -> Vect {
  let g = Vect::get(c, row)
  if g.equal(@zarith.Q::zero()) {
    row
  } else {
    Vect::mul_add(g, e, @zarith.Q::one(), Vect::set(c, @zarith.Q::zero(), row))
  }
}

///|
/// [pivot_with]
fn simplex_pivot_with(
  m : SimplexTableau,
  v : Int32,
  p : Vect,
) -> SimplexTableau {
  polynomial_map_map(r => simplex_pivot_row(r, v, p), m)
}

///|
/// [pivot m r c]
fn simplex_pivot(
  m : SimplexTableau,
  r : Int32,
  c : Int32,
) -> SimplexTableau raise Failure {
  simplex_nb_pivot.val = simplex_nb_pivot.val + 1
  let row = simplex_safe_find("pivot", r, m)
  let piv = simplex_solve_column(c, r, row)
  simplex_pivot_with(m.remove(r), c, piv).insert(c, piv)
}

///|
/// [adapt_unbounded]
fn simplex_adapt_unbounded(
  vr : Int32,
  x : Int32,
  tbl : SimplexTableau,
) -> SimplexTableau raise {
  let v = match tbl.get(vr) {
    Some(v) => v
    None => raise @clib.NotFound
  }
  if Vect::get_cst(v).geq(@zarith.Q::zero()) {
    tbl
  } else {
    simplex_pivot(tbl, vr, x)
  }
}

///|
/// [get_base]
fn simplex_get_base(tbl : SimplexTableau) -> Array[Int32] {
  tbl.keys().collect()
}

///|
/// [simplex opt vr rst tbl]
fn simplex_simplex(
  opt : Bool,
  vr : Int32,
  rst : SimplexRestricted,
  tbl : SimplexTableau,
) -> (SimplexTableau, SimplexResult) raise {
  let b : Array[Array[Int32]] = []
  let mut tbl = tbl
  while true {
    if simplex_debug {
      let base = simplex_get_base(tbl)
      if b.contains(base) {
        vect_printf("Cycling detected\n")
      } else {
        b.push(base)
      }
    }
    if simplex_debug && !simplex_is_feasible(rst, tbl) {
      let m = simplex_unfeasible(rst, tbl)
      vect_printf("Simplex error\n")
      vect_printf("The current tableau is not feasible\n")
      vect_printf(
        "Restricted >= " + vect_sprint(SimplexRestricted::pp, rst) + "\n",
      )
      vect_printf(vect_sprint(simplex_output_tableau, tbl))
      vect_printf(
        "Error for variables " + vect_sprint(simplex_output_vars, m) + "\n",
      )
    }
    if !opt {
      let v = match tbl.get(vr) {
        Some(v) => v
        None => raise @clib.NotFound
      }
      if Vect::get_cst(v).geq(@zarith.Q::zero()) {
        return (tbl, Feas)
      }
    }
    match simplex_find_pivot(vr, rst, tbl) {
      Done(r) =>
        match r {
          Max(_) => return (tbl, r)
          Ubnd(x) => {
            let tp = simplex_adapt_unbounded(vr, x, tbl)
            return (tp, r)
          }
          Feas => raise @clib.InvalidArgument("find_pivot")
        }
      Pivot(i, j, s) => {
        if simplex_debug {
          vect_printf("Find pivot for x\{vr}(\{s.to_string()})\n")
          vect_printf("Leaving variable x\{i}\n")
          vect_printf("Entering variable x\{j}\n")
        }
        tbl = simplex_pivot(tbl, i, j)
      }
    }
  }
  abort("unreachable")
}

///|
/// [certificate]
priv enum SimplexCertificate {
  Unsat(Vect)
  Sat(SimplexTableau, Int32?)
}

///|
/// [normalise_row t v]: a row obtained by pivoting the basic variables of
/// the vector v
fn simplex_normalise_row(t : SimplexTableau, v : Vect) -> Vect {
  let vp = Vect::fold(
    (acc, vr, ai) => {
      match t.get(vr) {
        Some(e) => Vect::add(Vect::mul(ai, e), acc)
        None => Vect::add(Vect::set(vr, ai, Vect::null()), acc)
      }
    },
    Vect::null(),
    v,
  )
  if simplex_debug {
    vect_printf("Normalised Optimising " + vect_sprint(LinPoly::pp, vp) + "\n")
  }
  vp
}

///|
/// [add_row]
fn simplex_add_row(nw : Int32, t : SimplexTableau, v : Vect) -> SimplexTableau {
  t.insert(nw, simplex_normalise_row(t, v))
}

///|
/// [push_real] performs reasoning over the rationals
fn simplex_push_real(
  opt : Bool,
  nw : Int32,
  v : Vect,
  rst : SimplexRestricted,
  t : SimplexTableau,
) -> SimplexCertificate raise {
  if simplex_debug {
    vect_printf(
      "Current Tableau\n" + vect_sprint(simplex_output_tableau, t) + "\n",
    )
    vect_printf(
      "Optimising " +
      vect_sprint(LinPoly::pp_var, nw) +
      "=" +
      vect_sprint(LinPoly::pp, v) +
      "\n",
    )
  }
  let (tp, r) = simplex_simplex(opt, nw, rst, simplex_add_row(nw, t, v))
  // Look at the optimal
  match r {
    Ubnd(x) => {
      if simplex_debug {
        vect_printf(
          "The objective is unbounded (variable " +
          vect_sprint(LinPoly::pp_var, x) +
          ")\n",
        )
      }
      Sat(tp, Some(x)) // This is sat and we can extract a value
    }
    Feas => Sat(tp, None)
    Max(n) => {
      if simplex_debug {
        vect_printf("The objective is maximised \{n.to_string()}\n")
        let row = match tp.get(nw) {
          Some(row) => row
          None => raise @clib.NotFound
        }
        vect_printf(
          vect_sprint(LinPoly::pp_var, nw) +
          " = " +
          vect_sprint(simplex_pp_row, row) +
          "\n",
        )
      }
      if n.geq(@zarith.Q::zero()) {
        Sat(tp, None)
      } else {
        let vp = simplex_safe_find("push_real", nw, tp)
        SimplexCertificate::Unsat(
          Vect::set(
            nw,
            @zarith.Q::one(),
            Vect::set(
              0,
              @zarith.Q::zero(),
              Vect::mul(@zarith.Q::minus_one(), vp),
            ),
          ),
        )
      }
    }
  }
}

///|
/// [find_solution]
fn simplex_find_solution(rst : SimplexRestricted, tbl : SimplexTableau) -> Vect {
  tbl.fold(init=Vect::null(), (res, vr, v) => {
    if SimplexRestricted::is_restricted(vr, rst) {
      res
    } else {
      Vect::set(vr, Vect::get_cst(v), res)
    }
  })
}

///|
/// [find_full_solution]
fn simplex_find_full_solution(
  _rst : SimplexRestricted,
  tbl : SimplexTableau,
) -> Vect {
  tbl.fold(init=Vect::null(), (res, vr, v) => {
    Vect::set(vr, Vect::get_cst(v), res)
  })
}

///|
/// [choose_conflict sol l]
fn simplex_choose_conflict(
  sol : Vect,
  l : @list.List[(Int32, Vect)],
) -> ((Int32, Vect), @list.List[(Int32, Vect)])? {
  let esol = Vect::set(0, @zarith.Q::one(), sol)
  fn most_violating(
    l : @list.List[(Int32, Vect)],
    e : @zarith.Q,
    xv : (Int32, Vect),
    rst : @list.List[(Int32, Vect)],
  ) -> ((Int32, Vect), @list.List[(Int32, Vect)])? {
    match l {
      Empty => Some((xv, rst))
      More((xp, vp), tail=l) => {
        let ep = Vect::dotproduct(esol, vp)
        if ep.leq(e) {
          most_violating(l, ep, (xp, vp), rst.prepend(xv))
        } else {
          most_violating(l, e, xv, rst.prepend((xp, vp)))
        }
      }
    }
  }

  match l {
    Empty => None
    More((x, v), tail=l) => {
      let e = Vect::dotproduct(esol, v)
      most_violating(l, e, (x, v), @list.List([]))
    }
  }
}

///|
/// [solve opt l rst t]
fn simplex_solve(
  opt : Bool,
  l : @list.List[(Int32, Vect)],
  rst : SimplexRestricted,
  t : SimplexTableau,
) -> SimplexSum[(SimplexRestricted, SimplexTableau, Int32?), Vect] raise {
  let sol = simplex_find_solution(rst, t)
  match simplex_choose_conflict(sol, l) {
    None => Inl((rst, t, None))
    Some(((vr, v), l)) =>
      match
        simplex_push_real(opt, vr, v, SimplexRestricted::set_exc(vr, rst), t) {
        Sat(tp, x) =>
          match l {
            Empty => Inl((rst, tp, x))
            _ => simplex_solve(opt, l, rst, tp)
          }
        SimplexCertificate::Unsat(c) => Inr(c)
      }
  }
}

///|
/// [fresh_var l]
fn simplex_fresh_var(l : @list.List[Cstr]) -> Int32 {
  let s = l.fold(init=@sorted_set.SortedSet::empty(), (acc, c) => {
    acc.union(Vect::variables(c.coeffs))
  })
  1 +
  (match s.max_option() {
    Some(m) => m
    None => 0 // Not_found
  })
}

///|
/// [PrfEnv]
priv enum SimplexPrfEnv {}

///|
/// [PrfEnv.register]
fn SimplexPrfEnv::register(
  prf : WithProof,
  env : @sorted_map.SortedMap[Int32, WithProof],
) -> (Int32, @sorted_map.SortedMap[Int32, WithProof]) {
  let fr = MonT::get_fresh()
  (fr, env.insert(fr, prf))
}

///|
/// [PrfEnv.find]
fn SimplexPrfEnv::find(
  idx : Int32,
  env : @sorted_map.SortedMap[Int32, WithProof],
) -> WithProof raise @clib.NotFound {
  match env.get(idx) {
    Some(wp) => wp
    None => raise @clib.NotFound
  }
}

///|
/// [PrfEnv.of_list acc env l]
fn SimplexPrfEnv::of_list(
  acc : @list.List[(Int32, Vect)],
  env : @sorted_map.SortedMap[Int32, WithProof],
  l : @list.List[WithProof],
) -> (@list.List[(Int32, Vect)], @sorted_map.SortedMap[Int32, WithProof]) raise {
  match l {
    Empty => (acc, env)
    More(wp, tail=l) => {
      let ((lp, op), _) = WithProof::repr(wp)
      match op {
        Gt => raise Strict // Should be eliminated earlier
        Ge => {
          // Simply register
          let (f, envp) = SimplexPrfEnv::register(wp, env)
          SimplexPrfEnv::of_list(acc.prepend((f, lp)), envp, l)
        }
        Eq => {
          // Generate two constraints
          let (f1, env) = SimplexPrfEnv::register(wp, env)
          let wpp = WithProof::neg(wp)
          let (f2, env) = SimplexPrfEnv::register(wpp, env)
          let ((lpp, _), _) = WithProof::repr(wpp)
          SimplexPrfEnv::of_list(
            acc.prepend((f2, lpp)).prepend((f1, lp)),
            env,
            l,
          )
        }
      }
    }
  }
}

///|
/// [make_env l]
fn simplex_make_env(
  l : @list.List[Cstr],
) -> (@list.List[(Int32, Vect)], @sorted_map.SortedMap[Int32, WithProof]) raise {
  SimplexPrfEnv::of_list(
    @list.List([]),
    @sorted_map.SortedMap::empty(),
    l.mapi((i, x) => (x, Hyp(i))).rev_map(WithProof::of_cstr),
  )
}

///|
/// [Simplex.find_point l]
pub fn Simplex::find_point(l : @list.List[Cstr]) -> Vect? raise {
  let vr = simplex_fresh_var(l)
  MonT::safe_reserve(vr)
  let (lp, _) = simplex_make_env(l)
  match
    simplex_solve(
      false,
      lp,
      SimplexRestricted::make(vr),
      @sorted_map.SortedMap::empty(),
    ) {
    Inl((rst, t, _)) => Some(simplex_find_solution(rst, t))
    _ => None
  }
}

///|
/// [make_certificate env l]: each proof of the environment is assumed to be
/// either an hypothesis [Hyp i] or its negation [MulC(-1,Hyp i)]
fn simplex_make_certificate(
  env : @sorted_map.SortedMap[Int32, WithProof],
  l : Vect,
) -> Vect raise {
  Vect::normalise(
    Vect::fold(
      (acc, x, n) => {
        let wp = SimplexPrfEnv::find(x, env)
        match WithProof::proof(wp) {
          Hyp(i) => Vect::set(i, n, acc)
          MulC(_, Hyp(i)) => Vect::set(i, n.neg(), acc)
          _ => raise Failure("make_certificate: invalid proof")
        }
      },
      Vect::null(),
      l,
    ),
  )
}

///|
/// [Simplex.find_unsat_certificate l]
pub fn Simplex::find_unsat_certificate(l : @list.List[Cstr]) -> Vect? raise {
  let (lp, env) = simplex_make_env(l)
  let vr = simplex_fresh_var(l)
  match
    simplex_solve(
      false,
      lp,
      SimplexRestricted::make(vr),
      @sorted_map.SortedMap::empty(),
    ) {
    Inr(c) => Some(simplex_make_certificate(env, c))
    Inl(_) => None
  }
}

///|
/// [make_farkas_certificate env v]
fn simplex_make_farkas_certificate(
  env : @sorted_map.SortedMap[Int32, WithProof],
  v : Vect,
) -> PrfRule raise @clib.NotFound {
  Vect::fold(
    (acc, x, n) => {
      let wp = SimplexPrfEnv::find(x, env)
      ProofFormat::add_proof(
        acc,
        ProofFormat::mul_cst_proof(n, WithProof::proof(wp)),
      )
    },
    Zero,
    v,
  )
}

///|
/// [make_farkas_proof env v]
fn simplex_make_farkas_proof(
  env : @sorted_map.SortedMap[Int32, WithProof],
  v : Vect,
) -> WithProof raise @clib.NotFound {
  Vect::fold(
    (wp, x, n) => {
      WithProof::addition(
        wp,
        WithProof::mul_cst(n, SimplexPrfEnv::find(x, env)),
      )
    },
    WithProof::zero(),
    v,
  )
}

///|
/// [frac_num n]
fn simplex_frac_num(n : @zarith.Q) -> @zarith.Q {
  n - vect_qfloor(n)
}

///|
/// [hitkind]
priv enum SimplexHit[A, B] {
  Forget // Not interesting
  Hit(A) // Yes, we have a positive result
  Keep(B)
}

///|
/// [violation sol vect]
fn simplex_violation(sol : Vect, vect : Vect) -> @zarith.Q {
  let sol = Vect::set(0, @zarith.Q::one(), sol)
  let c = Vect::get(0, vect)
  if @zarith.Q::zero().equal(c) {
    Vect::dotproduct(sol, vect)
  } else {
    (Vect::dotproduct(sol, vect) / c).abs()
  }
}

///|
/// [cut env rmin sol rst tbl (x, v)]
fn simplex_cut(
  env : @sorted_map.SortedMap[Int32, WithProof],
  _rmin : Int32?,
  sol : Vect,
  rst : SimplexRestricted,
  _tbl : SimplexTableau,
  xv : (Int32, Vect),
) -> SimplexHit[(Int32, WithProof), (Int32, Vect)] raise {
  let (x, v) = xv
  let (n, r) = Vect::decomp_cst(v)
  let fn_ = simplex_frac_num(n.abs())
  if fn_.equal(@zarith.Q::zero()) {
    Forget // The solution is integral
  } else {
    // The cut construction is from: Letchford and Lodi. Strengthening
    // Chvatal-Gomory cuts and Gomory fractional cuts. We implement the
    // classic Proposition 2 from the "known results".
    let n0_5 = @zarith.Q::one() / @micromega_core.NumQ::two()
    // If the fractional part [fn] is small, we construct the t-cut. If the
    // fractional part [fn] is big, we construct the t-cut of the negated
    // row. (This is only a cut if all the fractional variables are
    // restricted.)
    let ccoeff_prop2 = {
      let tmin = if fn_.lt(n0_5) {
        // t-cut
        vect_qceiling(n0_5 / fn_)
      } else {
        // multiply by -1 & t-cut
        vect_qceiling(n0_5 / (@zarith.Q::one() - fn_)).neg()
      }
      ("Prop2", (v : @zarith.Q) => simplex_frac_num(v * tmin))
    }
    let ccoeff = ccoeff_prop2
    let cut_vector = (ccoeff : (@zarith.Q) -> @zarith.Q) => {
      Vect::fold(
        (acc, x, n) => {
          if SimplexRestricted::is_restricted(x, rst) {
            Vect::set(x, ccoeff(n), acc)
          } else {
            acc
          }
        },
        Vect::null(),
        r,
      )
    }
    let lcut = (
      ccoeff.0,
      simplex_make_farkas_proof(env, Vect::normalise(cut_vector(ccoeff.1))),
    )
    let check_cutting_plane = (pc : (String, WithProof)) => {
      let (p, c) = pc
      match WithProof::cutting_plane(c) {
        None => {
          if simplex_debug {
            vect_printf(
              p +
              ": This is not a cutting plane for " +
              vect_sprint(LinPoly::pp_var, x) +
              "\n" +
              vect_sprint(WithProof::output, c) +
              ":",
            )
          }
          None
        }
        Some(wp) => {
          if simplex_debug {
            vect_printf(
              p +
              ": This is a cutting plane for " +
              vect_sprint(LinPoly::pp_var, x) +
              ":",
            )
            vect_printf(
              "(viol " +
              simplex_violation(sol, WithProof::polynomial(wp))
              .to_float()
              .to_string() +
              ") " +
              vect_sprint(WithProof::output, wp) +
              "\n",
            )
          }
          Some((x, wp))
        }
      }
    }
    match check_cutting_plane(lcut) {
      Some(r) => Hit(r)
      None => {
        let has_unrestricted = Vect::fold(
          (acc, v, _) => acc || !SimplexRestricted::is_restricted(v, rst),
          false,
          r,
        )
        if has_unrestricted {
          Keep((x, v))
        } else {
          Forget
        }
      }
    }
  }
}

///|
/// [merge_result_old oldr f x] ([f] is not applied once a hit is found)
fn[A, B, X] simplex_merge_result_old(
  oldr : SimplexHit[A, B],
  f : (X) -> SimplexHit[A, B] raise,
  x : X,
) -> SimplexHit[A, B] raise {
  match oldr {
    Hit(v) => Hit(v)
    Forget =>
      match f(x) {
        Forget => Forget
        Hit(v) => Hit(v)
        Keep(v) => Keep(v)
      }
    Keep(v) =>
      match f(x) {
        Forget => Keep(v)
        Keep(_) => Keep(v)
        Hit(v) => Hit(v)
      }
  }
}

///|
/// [merge_best lt oldr newr]
fn[A, B] simplex_merge_best(
  lt : (A, A) -> Bool,
  oldr : SimplexHit[A, B],
  newr : SimplexHit[A, B],
) -> SimplexHit[A, B] {
  match (oldr, newr) {
    (x, Forget) => x
    (Hit(v), Hit(vp)) => if lt(v, vp) { Hit(v) } else { Hit(vp) }
    (_, Hit(v)) | (Hit(v), _) => Hit(v)
    (Forget, Keep(v)) => Keep(v)
    (Keep(_), Keep(vp)) => Keep(vp)
  }
}

///|
/// [find_cut nb env u sol rst tbl]
fn simplex_find_cut(
  nb : Int32,
  env : @sorted_map.SortedMap[Int32, WithProof],
  u : Int32?,
  sol : Vect,
  rst : SimplexRestricted,
  tbl : SimplexTableau,
) -> SimplexHit[(Int32, WithProof), (Int32, Vect)] raise {
  if nb == 0 {
    tbl.fold(init=Forget, (acc, x, v) => {
      simplex_merge_result_old(
        acc,
        xv => simplex_cut(env, u, sol, rst, tbl, xv),
        (x, v),
      )
    })
  } else {
    let lt = (a : (Int32, WithProof), b : (Int32, WithProof)) => {
      ProofFormat::pr_size(WithProof::proof(a.1)).lt(
        ProofFormat::pr_size(WithProof::proof(b.1)),
      )
    }
    tbl.fold(init=Forget, (acc, x, v) => {
      simplex_merge_best(lt, acc, simplex_cut(env, u, sol, rst, tbl, (x, v)))
    })
  }
}

///|
/// [find_split env tbl rst]
fn simplex_find_split(
  env : @sorted_map.SortedMap[Int32, WithProof],
  tbl : SimplexTableau,
  rst : SimplexRestricted,
) -> (Vect, @zarith.Q)? raise @clib.NotFound {
  let is_split = (x : Int32, v : Vect) => {
    let (v, n) = {
      let (n, _) = Vect::decomp_cst(v)
      if SimplexRestricted::is_restricted(x, rst) {
        let (np, v) = Vect::decomp_cst(
          WithProof::polynomial(SimplexPrfEnv::find(x, env)),
        )
        (v, n - np)
      } else {
        (Vect::set(x, @zarith.Q::one(), Vect::null()), n)
      }
    }
    if SimplexRestricted::is_restricted(x, rst) {
      None
    } else {
      let fn_ = simplex_frac_num(n)
      if fn_.equal(@zarith.Q::zero()) {
        None
      } else {
        let fn_ = fn_.abs()
        let score = @zarith.Q::min(fn_, @zarith.Q::one() - fn_)
        let vect = Vect::add(Vect::cst(n.neg()), v)
        Some((Vect::normalise(vect), score))
      }
    }
  }
  tbl.fold(init=None, (acc, x, v) => {
    match is_split(x, v) {
      None => acc
      Some((v, s)) =>
        match acc {
          None => Some((v, s))
          Some((_, sp)) => if sp.gt(s) { acc } else { Some((v, s)) }
        }
    }
  })
}

///|
/// [var_of_vect]
fn simplex_var_of_vect(v : Vect) -> Int32 {
  Vect::decomp_fst(v).0.0
}

///|
/// [eliminate_variable (bounded, env, tbl) x]
fn simplex_eliminate_variable(
  acc : (
    @sorted_map.SortedMap[Int32, (Int32, Int32, Int32)],
    @sorted_map.SortedMap[Int32, WithProof],
    SimplexTableau,
  ),
  x : Int32,
) -> (
  @sorted_map.SortedMap[Int32, (Int32, Int32, Int32)],
  @sorted_map.SortedMap[Int32, WithProof],
  SimplexTableau,
) raise @clib.NotFound {
  let (bounded, env, tbl) = acc
  if simplex_debug {
    vect_printf(
      "Eliminating variable " +
      vect_sprint(LinPoly::pp_var, x) +
      " from tableau\n" +
      vect_sprint(simplex_output_tableau, tbl) +
      "\n",
    )
  }
  // We identify the new variables with the constraint.
  let vr = MonT::get_fresh()
  let vr1 = MonT::get_fresh()
  let vr2 = MonT::get_fresh()
  let z = LinPoly::var_(vr1)
  let zv = simplex_var_of_vect(z)
  let t = LinPoly::var_(vr2)
  let tv = simplex_var_of_vect(t)
  // x = z - t
  let xdef = Vect::add(z, Vect::uminus(t))
  let xp = WithProof::def(
    Vect::set(x, @zarith.Q::one(), Vect::uminus(xdef)),
    Eq,
    vr,
  )
  let zp = WithProof::def(z, Ge, zv)
  let tp = WithProof::def(t, Ge, tv)
  // Pivot the current tableau using xdef
  let tbl = polynomial_map_map(v => Vect::subst(x, xdef, v), tbl)
  // Pivot the proof environment
  let env = polynomial_map_map(
    lp => {
      let ai = Vect::get(x, WithProof::polynomial(lp))
      if ai.equal(@zarith.Q::zero()) {
        lp
      } else {
        WithProof::addition(WithProof::mul_cst(ai.neg(), xp), lp)
      }
    },
    env,
  )
  // Add the variables to the environment
  let env = env.insert(tv, tp).insert(zv, zp).insert(vr, xp)
  // Remember the mapping
  let bounded = bounded.insert(x, (vr, zv, tv))
  if simplex_debug {
    vect_printf(
      "Tableau without\n " + vect_sprint(simplex_output_tableau, tbl) + "\n",
    )
    vect_printf("Environment\n " + vect_sprint(simplex_output_env, env) + "\n")
  }
  (bounded, env, tbl)
}

///|
/// The result of [push_real] seen by [integer_solver].
type SimplexIRes = SimplexSum[(SimplexRestricted, SimplexTableau, Int32?), Vect]

///|
/// [insert_row vr v rst tbl]
fn simplex_insert_row(
  vr : Int32,
  v : Vect,
  rst : SimplexRestricted,
  tbl : SimplexTableau,
) -> SimplexIRes raise {
  match simplex_push_real(true, vr, v, rst, tbl) {
    Sat(tp, x) => Inl((SimplexRestricted::restrict(vr, rst), tp, x))
    SimplexCertificate::Unsat(c) => Inr(c)
  }
}

///|
/// [isolve env cr res] of [integer_solver]
fn simplex_isolve(
  nb : Ref[Int32],
  env : @sorted_map.SortedMap[Int32, WithProof],
  cr : Int32?,
  res : SimplexIRes,
) -> Proof? raise {
  nb.val = nb.val + 1
  match res {
    Inr(c) => {
      let cert = simplex_make_farkas_certificate(env, Vect::normalise(c))
      Some(Step(MonT::get_fresh(), cert, Done))
    }
    Inl((rst, tbl, _x)) => {
      if simplex_debug {
        vect_printf("Looking for a cut\n")
        vect_printf(
          "Restricted " + vect_sprint(SimplexRestricted::pp, rst) + " ...\n",
        )
        vect_printf(
          "Current Tableau\n" + vect_sprint(simplex_output_tableau, tbl) + "\n",
        )
      }
      if nb.val % 3 == 0 {
        match simplex_find_split(env, tbl, rst) {
          None => None // There is no hope, there should be an integer solution
          Some((v, s)) => {
            let vr = MonT::get_fresh()
            let wp1 = WithProof::def(v, Ge, vr)
            let wp2 = WithProof::def(
              Vect::mul(@zarith.Q::minus_one(), v),
              Ge,
              vr,
            )
            // the scrutinee of a match on a tuple is evaluated from the left
            let c1 = WithProof::cutting_plane(wp1)
            let c2 = WithProof::cutting_plane(wp2)
            match (c1, c2) {
              (None, _) | (_, None) =>
                raise Failure("Error: splitting over an integer variable")
              (Some(wp1), Some(wp2)) => {
                if simplex_debug {
                  vect_printf(
                    "Splitting over (\{s.to_string()}) " +
                    vect_sprint(LinPoly::pp_var, vr) +
                    ":" +
                    vect_sprint(WithProof::output, wp1) +
                    " or " +
                    vect_sprint(WithProof::output, wp2) +
                    " \n",
                  )
                }
                let (v1p, v2p) = (
                  WithProof::polynomial(wp1),
                  WithProof::polynomial(wp2),
                )
                if simplex_debug {
                  vect_printf(
                    "Solving with " + vect_sprint(LinPoly::pp, v1p) + "\n",
                  )
                }
                let res1 = simplex_insert_row(
                  vr,
                  v1p,
                  SimplexRestricted::set_exc(vr, rst),
                  tbl,
                )
                let prf1 = simplex_isolve(
                  nb,
                  env.insert(vr, WithProof::def(v1p, Ge, vr)),
                  cr,
                  res1,
                )
                match prf1 {
                  None => None
                  Some(prf1) => {
                    let (prfp, hyps) = ProofFormat::simplify_proof(prf1)
                    if !hyps.contains(vr) {
                      Some(prfp)
                    } else {
                      if simplex_debug {
                        vect_printf(
                          "Solving with " + vect_sprint(Vect::pp, v2p) + "\n",
                        )
                      }
                      let res2 = simplex_insert_row(
                        vr,
                        v2p,
                        SimplexRestricted::set_exc(vr, rst),
                        tbl,
                      )
                      let prf2 = simplex_isolve(
                        nb,
                        env.insert(vr, WithProof::def(v2p, Ge, vr)),
                        cr,
                        res2,
                      )
                      match prf2 {
                        None => None
                        Some(prf2) => Some(Split(vr, v, prf1, prf2))
                      }
                    }
                  }
                }
              }
            }
          }
        }
      } else {
        let sol = simplex_find_full_solution(rst, tbl)
        match simplex_find_cut(nb.val % 2, env, cr, sol, rst, tbl) {
          Forget => None // There is no hope, there should be an integer solution
          Hit((cr, wp)) => {
            let ((v, op), cut) = WithProof::repr(wp)
            let vr = MonT::get_fresh()
            if op == Eq {
              // This is a contradiction
              Some(Step(vr, CutPrf(cut), Done))
            } else {
              let res = simplex_insert_row(
                vr,
                v,
                SimplexRestricted::set_exc(vr, rst),
                tbl,
              )
              let prf = simplex_isolve(
                nb,
                env.insert(vr, WithProof::def(v, op, vr)),
                Some(cr),
                res,
              )
              match prf {
                None => None
                Some(p) => Some(Step(vr, CutPrf(cut), p))
              }
            }
          }
          Keep((x, v)) => {
            if simplex_debug {
              vect_printf(
                "Remove " + vect_sprint(LinPoly::pp_var, x) + " from Tableau\n",
              )
            }
            let (bounded, env, tbl) = Vect::fold(
              (acc, x, _) => {
                if x != 0 && !SimplexRestricted::is_restricted(x, rst) {
                  simplex_eliminate_variable(acc, x)
                } else {
                  acc
                }
              },
              (@sorted_map.SortedMap::empty(), env, tbl),
              v,
            )
            let prf = simplex_isolve(nb, env, cr, Inl((rst, tbl, None)))
            match prf {
              None => None
              Some(pf) =>
                Some(
                  bounded.fold(init=pf, (acc, x, vzt) => {
                    let (vr, zv, tv) = vzt
                    Proof::ExProof(vr, zv, tv, x, zv, tv, acc)
                  }),
                )
            }
          }
        }
      }
    }
  }
}

///|
/// The inner [integer_solver lp]
fn simplex_integer_solver_rec(lp : @list.List[WithProof]) -> Proof? raise {
  let vr0 = MonT::get_fresh()
  // Initialise the proof environment mapping variables of the simplex to
  // their proof.
  let (lpp, env) = SimplexPrfEnv::of_list(
    @list.List([]),
    @sorted_map.SortedMap::empty(),
    lp.rev(),
  )
  let nb : Ref[Int32] = { val: 0, }
  let res = simplex_solve(
    true,
    lpp,
    SimplexRestricted::make(vr0),
    @sorted_map.SortedMap::empty(),
  )
  simplex_isolve(nb, env, None, res)
}

///|
/// [Simplex.integer_solver lp]
pub fn Simplex::integer_solver(lp : @list.List[WithProof]) -> Proof? raise {
  simplex_nb_pivot.val = 0
  if simplex_debug {
    vect_printf(
      "Input integer solver\n" + vect_sprint(WithProof::output_sys, lp) + "\n",
    )
  }
  match simplex_integer_solver_rec(lp) {
    None => {
      simplex_profile_info.val.val = simplex_profile_info.val.val.prepend(
        (false, simplex_nb_pivot.val),
      )
      None
    }
    Some(prf) => {
      simplex_profile_info.val.val = simplex_profile_info.val.val.prepend(
        (true, simplex_nb_pivot.val),
      )
      if simplex_debug {
        vect_printf(
          "Proof " + vect_sprint(ProofFormat::output_proof, prf) + "\n",
        )
      }
      Some(prf)
    }
  }
}
