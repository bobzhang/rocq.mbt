// Port of plugins/micromega/linsolve.ml (+ linsolve.mli): a solver that
// generates all the integer solutions of a (small) system of linear
// equations with positive variables and coefficients (interval analysis,
// substitutions, enumeration).
//
// Deviations:
// - The public functions are methods of the namespace [Linsolve]; the
//   submodules [Itv], [ItvMap] and [Eqn] are the namespaces
//   [LinsolveItv], [LinsolveItvMap] and [LinsolveEqn] (private); the types
//   [system], [eqn] and [solution] are [LinsolveSystem], [LinsolveEqnT]
//   and [LinsolveSolution].
// - OCaml's [int] has 63 bits, MoonBit's [Int] 32: [Itv.top] is
//   [(Int.min, Int.max)] of 32-bit integers (it is only the initial
//   accumulator of [ItvMap.pick]); the coefficients and constants (degrees
//   of monomials) are small.
// - The exceptions [Itv.Empty] and [Unsat] are private suberrors (they do
//   not escape [solve_and_enum]); [ItvMap.pick]'s and [ItvMap.find]'s
//   [Not_found] is [@clib.NotFound] (it escapes [solve_and_enum], as
//   upstream).
// - [ItvMap.merge] (in [merge]) calls [Eqn.add] in increasing order of the
//   indices (upstream's order depends on the shape of the trees; the only
//   observable effect is the "add(duplicate)" message, printed when the
//   system is ill-formed).
// - Integer division and modulo by zero (a zero coefficient, which the
//   callers never build) raise [@zarith.DivisionByZero] (OCaml's
//   [Division_by_zero]) instead of aborting.
// - [Printf.printf] (debug output, and the messages printed on ill-formed
//   systems) writes to OCaml's stdout ([@vernac.stdout_channel]).

///|
/// [Linsolve.var]
pub type LinsolveVar = Int32

///|
/// [Linsolve.id]
pub type LinsolveId = Int32

///|
/// [Linsolve.eqn] ([Eqn.t]): a1.x1 + ... + an.xn = a0
pub type LinsolveEqnT = (@list.List[(Int32, Int32)], Int32)

///|
/// [Linsolve.system]
pub type LinsolveSystem = @sorted_map.SortedMap[Int32, LinsolveEqnT]

///|
/// [Linsolve.solution]: assigns a value to each variable
pub type LinsolveSolution = @list.List[(Int32, Int32)]

///|
/// [Itv.Empty]
priv suberror LinsolveEmpty

///|
/// [Unsat]
priv suberror LinsolveUnsat

///|
/// [Itv]: closed intervals of integers
priv enum LinsolveItv {}

///|
/// [Itv.debug]
let linsolve_itv_debug : Bool = false

///|
/// [Itv.output]
fn LinsolveItv::output(o : StringBuilder, i : (Int32, Int32)) -> Unit {
  o.write_string("[\{i.0},\{i.1}]")
}

///|
/// [Itv.wf]: prints an error on OCaml's stdout if the interval is empty
fn LinsolveItv::wf(i : (Int32, Int32)) -> Unit {
  let (lb, ub) = i
  if lb <= ub {
    ()
  } else {
    vect_printf("error " + vect_sprint(LinsolveItv::output, i) + "\n")
  }
}

///|
/// [Itv.mul_cst c (lb,ub)] requires c > 0
fn LinsolveItv::mul_cst(c : Int32, i : (Int32, Int32)) -> (Int32, Int32) {
  (c * i.0, c * i.1)
}

///|
/// [Itv.opp] is multiplication by -1
fn LinsolveItv::opp(i1 : (Int32, Int32)) -> (Int32, Int32) {
  let i = (-i1.1, -i1.0)
  if linsolve_itv_debug {
    vect_printf(
      "opp " +
      vect_sprint(LinsolveItv::output, i1) +
      " -> " +
      vect_sprint(LinsolveItv::output, i) +
      "\n",
    )
  }
  i
}

///|
/// [Itv.div (lb,ub) c] requires c > 0, lb >= 0
fn LinsolveItv::div(i : (Int32, Int32), c : Int32) -> (Int32, Int32) raise {
  let (lb, ub) = i
  if c == 0 {
    raise @zarith.DivisionByZero
  }
  let lbp = lb / c + (if lb % c == 0 { 0 } else { 1 })
  let ubp = ub / c
  if lbp <= ubp {
    let r = (lbp, ubp)
    if linsolve_itv_debug {
      vect_printf(
        vect_sprint(LinsolveItv::output, i) +
        " div \{c} -> " +
        vect_sprint(LinsolveItv::output, r) +
        "\n",
      )
    }
    r
  } else {
    if linsolve_itv_debug {
      vect_printf(vect_sprint(LinsolveItv::output, i) + " div \{c} -> Empty \n")
    }
    raise LinsolveEmpty
  }
}

///|
/// [Itv.add]
fn LinsolveItv::add(i1 : (Int32, Int32), i2 : (Int32, Int32)) -> (Int32, Int32) {
  let i = (i1.0 + i2.0, i1.1 + i2.1)
  if linsolve_itv_debug {
    vect_printf(
      vect_sprint(LinsolveItv::output, i1) +
      " add " +
      vect_sprint(LinsolveItv::output, i2) +
      " -> " +
      vect_sprint(LinsolveItv::output, i) +
      "\n",
    )
  }
  i
}

///|
/// [Itv.inter]
fn LinsolveItv::inter(
  i1 : (Int32, Int32),
  i2 : (Int32, Int32),
) -> (Int32, Int32) raise LinsolveEmpty {
  let (lb1, ub1) = i1
  let (lb2, ub2) = i2
  let ub = if lb1 >= lb2 { lb1 } else { lb2 }
  let lb = if ub1 <= ub2 { ub1 } else { ub2 }
  if ub <= lb {
    let i = (ub, lb)
    if linsolve_itv_debug {
      vect_printf(
        vect_sprint(LinsolveItv::output, i1) +
        " inter " +
        vect_sprint(LinsolveItv::output, i2) +
        " -> " +
        vect_sprint(LinsolveItv::output, i) +
        "\n",
      )
    }
    i
  } else {
    if linsolve_itv_debug {
      vect_printf(
        vect_sprint(LinsolveItv::output, i1) +
        " inter " +
        vect_sprint(LinsolveItv::output, i2) +
        " -> Empty\n",
      )
    }
    raise LinsolveEmpty
  }
}

///|
/// [Itv.enum (lb,ub)] is only defined for finite intervals
fn LinsolveItv::enum_(i : (Int32, Int32)) -> (Int32, (Int32, Int32)?) {
  let (lb, ub) = i
  if lb == ub {
    (lb, None)
  } else {
    (lb, Some((lb + 1, ub)))
  }
}

///|
/// [Itv.range]
fn LinsolveItv::range(i : (Int32, Int32)) -> Int32 {
  i.1 - i.0 + 1
}

///|
/// [Itv.top]
fn LinsolveItv::top() -> (Int32, Int32) {
  (-2147483648, 2147483647)
}

///|
/// [Itv.lt]
fn LinsolveItv::lt(i1 : (Int32, Int32), i2 : (Int32, Int32)) -> Bool {
  LinsolveItv::range(i1) < LinsolveItv::range(i2)
}

///|
/// [ItvMap]
priv enum LinsolveItvMap {}

///|
/// [ItvMap.find]
fn LinsolveItvMap::find(
  v : Int32,
  m : @sorted_map.SortedMap[Int32, (Int32, Int32)],
) -> (Int32, Int32) raise @clib.NotFound {
  match m.get(v) {
    Some(i) => i
    None => raise @clib.NotFound
  }
}

///|
/// [ItvMap.refine_with]
fn LinsolveItvMap::refine_with(
  v : Int32,
  i : (Int32, Int32),
  m : @sorted_map.SortedMap[Int32, (Int32, Int32)],
) -> (Bool, (Int32, Int32), @sorted_map.SortedMap[Int32, (Int32, Int32)]) raise LinsolveEmpty {
  match m.get(v) {
    Some(i0) => {
      let ip = LinsolveItv::inter(i, i0)
      (LinsolveItv::lt(ip, i0), ip, m.insert(v, ip))
    }
    None => (true, i, m.insert(v, i))
  }
}

///|
/// [ItvMap.pick]
fn LinsolveItvMap::pick(
  m : @sorted_map.SortedMap[Int32, (Int32, Int32)],
) -> (Int32, (Int32, Int32)) raise @clib.NotFound {
  let (x, i, _) = m.fold(init=(-2147483648, LinsolveItv::top(), 2147483647), (
    acc,
    v,
    i,
  ) => {
    let (vp, ip, rp) = acc
    let r = LinsolveItv::range(i)
    if r < rp {
      (v, i, r)
    } else {
      (vp, ip, rp)
    }
  })
  if x == -2147483648 {
    raise @clib.NotFound
  } else {
    (x, i)
  }
}

///|
/// [ItvMap.output]
fn LinsolveItvMap::output(
  o : StringBuilder,
  m : @sorted_map.SortedMap[Int32, (Int32, Int32)],
) -> Unit {
  o.write_string("[")
  m.each((k, i) => o.write_string("x\{k} -> [\{i.0},\{i.1}] "))
  o.write_string("]")
}

///|
/// [Eqn]
priv enum LinsolveEqn {}

///|
/// [Eqn.empty]
fn LinsolveEqn::empty() -> LinsolveEqnT {
  (@list.List([]), 0)
}

///|
/// [Eqn.output_lin]
fn LinsolveEqn::output_lin(
  o : StringBuilder,
  l : @list.List[(Int32, Int32)],
) -> Unit {
  match l {
    Empty => o.write_string("0")
    More((x, v), tail=Empty) => o.write_string("\{v}.x\{x}")
    More((x, v), tail=lp) => {
      o.write_string("\{v}.x\{x} + ")
      LinsolveEqn::output_lin(o, lp)
    }
  }
}

///|
/// [Eqn.normalise]
fn LinsolveEqn::normalise(
  e : LinsolveEqnT,
) -> LinsolveEqnT? raise LinsolveUnsat {
  let (l, c) = e
  match l {
    Empty => if c == 0 { None } else { raise LinsolveUnsat }
    _ => Some((l, c))
  }
}

///|
/// [Eqn.no_dup]
fn LinsolveEqn::no_dup(l : @list.List[(Int32, Int32)]) -> Bool {
  match l {
    Empty => true
    More((x, _), tail=l) =>
      match l.lookup(x) {
        Some(_) => false
        None => LinsolveEqn::no_dup(l)
      }
  }
}

///|
/// [Eqn.add]
fn LinsolveEqn::add(e1 : LinsolveEqnT, e2 : LinsolveEqnT) -> LinsolveEqnT {
  let r = (e1.0.concat(e2.0), e1.1 + e2.1)
  if LinsolveEqn::no_dup(r.0) {
    ()
  } else {
    vect_printf(
      "add(duplicate)" +
      vect_sprint(LinsolveEqn::output_lin, e1.0) +
      " " +
      vect_sprint(LinsolveEqn::output_lin, e2.0),
    )
  }
  r
}

///|
/// [Eqn.itv_of_ax]
fn LinsolveEqn::itv_of_ax(
  m : @sorted_map.SortedMap[Int32, (Int32, Int32)],
  vc : (Int32, Int32),
) -> (Int32, Int32) raise @clib.NotFound {
  let (vr, coe) = vc
  LinsolveItv::mul_cst(coe, LinsolveItvMap::find(vr, m))
}

///|
/// [Eqn.itv_list]
fn LinsolveEqn::itv_list(
  m : @sorted_map.SortedMap[Int32, (Int32, Int32)],
  l : @list.List[(Int32, Int32)],
) -> (Int32, Int32) raise @clib.NotFound {
  l.fold(init=(0, 0), (i, vc) => {
    LinsolveItv::add(i, LinsolveEqn::itv_of_ax(m, vc))
  })
}

///|
/// [Eqn.get_remove]
fn LinsolveEqn::get_remove(
  x : Int32,
  l : @list.List[(Int32, Int32)],
) -> (Int32, @list.List[(Int32, Int32)]) {
  // [List.remove_assoc]: removes the first binding of [x]
  fn remove_assoc(
    l : @list.List[(Int32, Int32)],
  ) -> @list.List[(Int32, Int32)] {
    match l {
      Empty => l
      More((a, b), tail=lp) =>
        if a == x {
          lp
        } else {
          remove_assoc(lp).prepend((a, b))
        }
    }
  }

  let lp = remove_assoc(l)
  let c = match l.lookup(x) {
    Some(c) => c
    None => 0
  }
  (c, lp)
}

///|
/// [debug]
let linsolve_debug : Bool = false

///|
/// [init_bound m (v,c)]: given an equation a1.x1 + ... an.xn = c, bound all
/// the variables xi in [0; c/ai]
fn linsolve_init_bound(
  m : @sorted_map.SortedMap[Int32, (Int32, Int32)],
  e : LinsolveEqnT,
) -> @sorted_map.SortedMap[Int32, (Int32, Int32)] raise {
  let (v, c) = e
  match v {
    Empty => if c == 0 { m } else { raise LinsolveUnsat }
    More((x, v), tail=Empty) => {
      let (_, _, m) = LinsolveItvMap::refine_with(
        x,
        LinsolveItv::div((c, c), v),
        m,
      )
      m
    }
    _ =>
      v.fold(init=m, (m, vc) => {
        let (vr, coe) = vc
        if coe == 0 {
          raise @zarith.DivisionByZero
        }
        let (_, _, m) = LinsolveItvMap::refine_with(vr, (0, c / coe), m)
        m
      })
  }
}

///|
/// [init_bounds]
fn linsolve_init_bounds(
  sys : @list.List[LinsolveEqnT],
) -> @sorted_map.SortedMap[Int32, (Int32, Int32)] raise {
  let m = sys.fold(init=@sorted_map.SortedMap::empty(), linsolve_init_bound)
  if linsolve_debug {
    vect_printf("init_bound : " + vect_sprint(LinsolveItvMap::output, m) + "\n")
  }
  m
}

///|
/// [refine_bound p m acc (v,c)] improves the bounds of the equation
/// v + acc = c
fn linsolve_refine_bound(
  p : Bool,
  m : @sorted_map.SortedMap[Int32, (Int32, Int32)],
  acc : (Int32, Int32),
  e : LinsolveEqnT,
) -> (@sorted_map.SortedMap[Int32, (Int32, Int32)], Bool) raise {
  LinsolveItv::wf(acc)
  let (v, c) = e
  match v {
    Empty => (m, p)
    More((vr, coe), tail=vp) => {
      if linsolve_debug {
        vect_printf(
          "Refining \{coe}.x\{vr} + " +
          vect_sprint(LinsolveItv::output, acc) +
          " + " +
          vect_sprint(LinsolveEqn::output_lin, vp) +
          " = \{c}\n",
        )
      }
      let itv_acc_l = LinsolveItv::inter(
        (0, c),
        LinsolveItv::add(acc, LinsolveEqn::itv_list(m, vp)),
      )
      let itv_coe_var = LinsolveItv::add((c, c), LinsolveItv::opp(itv_acc_l))
      let i = LinsolveItv::div(itv_coe_var, coe)
      let (b, ip, m) = LinsolveItvMap::refine_with(vr, i, m)
      linsolve_refine_bound(
        p || b,
        m,
        LinsolveItv::add(LinsolveItv::mul_cst(coe, ip), acc),
        (vp, c),
      )
    }
  }
}

///|
/// [refine_bounds]
fn linsolve_refine_bounds(
  p : Bool,
  m : @sorted_map.SortedMap[Int32, (Int32, Int32)],
  l : @list.List[LinsolveEqnT],
) -> (@sorted_map.SortedMap[Int32, (Int32, Int32)], Bool) raise {
  l.fold(init=(m, p), (mp, eqn) => {
    linsolve_refine_bound(mp.1, mp.0, (0, 0), eqn)
  })
}

///|
/// [refine_until_fix]
fn linsolve_refine_until_fix(
  m : @sorted_map.SortedMap[Int32, (Int32, Int32)],
  l : @list.List[LinsolveEqnT],
) -> @sorted_map.SortedMap[Int32, (Int32, Int32)] raise {
  let mut m = m
  while true {
    let (mp, b) = linsolve_refine_bounds(false, m, l)
    if b {
      m = mp
    } else {
      return mp
    }
  }
  m
}

///|
/// [subst x a l]
fn linsolve_subst(
  x : Int32,
  a : Int32,
  l : @list.List[LinsolveEqnT],
) -> @list.List[LinsolveEqnT] raise LinsolveUnsat {
  l.fold(init=@list.List([]), (acc, e) => {
    let (v, c) = e
    let (coe, vp) = LinsolveEqn::get_remove(x, v)
    let cp = c - coe * a
    match vp {
      Empty => if cp == 0 { acc } else { raise LinsolveUnsat }
      _ => acc.prepend((vp, cp))
    }
  })
}

///|
/// [output_list]
fn[A] linsolve_output_list(
  elt : (StringBuilder, A) -> Unit,
  o : StringBuilder,
  l : @list.List[A],
) -> Unit {
  o.write_string("[")
  l.each(e => {
    elt(o, e)
    o.write_string("; ")
  })
  o.write_string("]")
}

///|
/// [Linsolve]
pub enum Linsolve {}

///|
/// [Linsolve.output_equations o l] prints the list of equations
pub fn Linsolve::output_equations(
  o : StringBuilder,
  l : @list.List[LinsolveEqnT],
) -> Unit {
  let output_equation = (o : StringBuilder, e : LinsolveEqnT) => {
    LinsolveEqn::output_lin(o, e.0)
    o.write_string(" = \{e.1}")
  }
  linsolve_output_list(output_equation, o, l)
}

///|
/// [output_intervals]
fn linsolve_output_intervals(
  o : StringBuilder,
  m : @sorted_map.SortedMap[Int32, (Int32, Int32)],
) -> Unit {
  m.each((k, v) => {
    o.write_string("x\{k}:")
    LinsolveItv::output(o, v)
    o.write_string(" ")
  })
}

///|
/// The inner [solve m l] of [solve_system]
fn linsolve_solve(
  m : @sorted_map.SortedMap[Int32, (Int32, Int32)],
  l : @list.List[LinsolveEqnT],
) -> @list.List[@sorted_map.SortedMap[Int32, (Int32, Int32)]] raise {
  if linsolve_debug {
    vect_printf("Solve " + vect_sprint(Linsolve::output_equations, l) + "\n")
  }
  match l {
    Empty => @list.singleton(m) // we have a solution
    _ =>
      try {
        let mp = linsolve_refine_until_fix(m, l)
        try {
          if linsolve_debug {
            vect_printf(
              "Refined " + vect_sprint(LinsolveItvMap::output, mp) + "\n",
            )
          }
          let (k, i) = LinsolveItvMap::pick(mp)
          let (v, itvp) = LinsolveItv::enum_(i)
          // We recursively solve using k = v
          let sol1 = linsolve_solve(m.remove(k), linsolve_subst(k, v, l)).map(s => {
            s.insert(k, (v, v))
          })
          let sol2 = match itvp {
            None => @list.List([])
            Some(itvp) =>
              // We recursively solve with a smaller interval
              linsolve_solve(m.insert(k, itvp), l)
          }
          sol1.concat(sol2)
        } catch {
          @clib.NotFound => {
            vect_printf(
              "NOT FOUND " +
              vect_sprint(Linsolve::output_equations, l) +
              " " +
              vect_sprint(linsolve_output_intervals, mp) +
              "\n",
            )
            raise @clib.NotFound
          }
          e => raise e
        }
      } catch {
        LinsolveUnsat | LinsolveEmpty as e => {
          if linsolve_debug {
            vect_printf("Unsat detected \{e}\n")
          }
          @list.List([])
        }
        e => raise e
      }
  }
}

///|
/// [solve_system]
fn linsolve_solve_system(
  l : @list.List[LinsolveEqnT],
) -> @list.List[@sorted_map.SortedMap[Int32, (Int32, Int32)]] raise {
  try {
    let l = l.filter_map(LinsolveEqn::normalise)
    linsolve_solve(linsolve_init_bounds(l), l)
  } catch {
    LinsolveEmpty | LinsolveUnsat => @list.List([])
    e => raise e
  }
}

///|
/// [enum_sol]
fn linsolve_enum_sol(
  m : @sorted_map.SortedMap[Int32, (Int32, Int32)],
) -> @list.List[LinsolveSolution] {
  fn augment_sols(
    x : Int32,
    lu : (Int32, Int32),
    s : @list.List[LinsolveSolution],
  ) -> @list.List[LinsolveSolution] {
    let (lb, ub) = lu
    let slb = if lb == 0 { s } else { s.rev_map(s => s.prepend((x, lb))) }
    if lb == ub {
      slb
    } else {
      let sl = augment_sols(x, (lb + 1, ub), s)
      slb.rev_concat(sl)
    }
  }

  m.fold(init=@list.singleton(@list.List([])), (acc, x, lu) => {
    augment_sols(x, lu, acc)
  })
}

///|
/// [enum_sols]
fn linsolve_enum_sols(
  l : @list.List[@sorted_map.SortedMap[Int32, (Int32, Int32)]],
) -> @list.List[LinsolveSolution] {
  l.fold(init=@list.List([]), (s, m) => linsolve_enum_sol(m).rev_concat(s))
}

///|
/// [Linsolve.solve_and_enum l] solves the system of equations and
/// enumerates all the solutions
pub fn Linsolve::solve_and_enum(
  l : @list.List[LinsolveEqnT],
) -> @list.List[LinsolveSolution] raise {
  linsolve_enum_sols(linsolve_solve_system(l))
}

///|
/// [output_solution]
fn linsolve_output_solution(o : StringBuilder, s : LinsolveSolution) -> Unit {
  let output_var_coef = (o : StringBuilder, xv : (Int32, Int32)) => {
    o.write_string("x\{xv.0}:\{xv.1}")
  }
  linsolve_output_list(output_var_coef, o, s)
  o.write_string("\n")
}

///|
/// [Linsolve.output_solutions o l] outputs the list of solutions
pub fn Linsolve::output_solutions(
  o : StringBuilder,
  l : @list.List[LinsolveSolution],
) -> Unit {
  linsolve_output_list(linsolve_output_solution, o, l)
}

///|
/// [Linsolve.empty] is the system with no equation
pub fn Linsolve::empty() -> LinsolveSystem {
  @sorted_map.SortedMap::empty()
}

///|
/// [Linsolve.set_constant i c s]: the equation [i] of the system [s] where
/// the constant a0 is set to [c]
pub fn Linsolve::set_constant(
  idx : Int32,
  c : Int32,
  s : LinsolveSystem,
) -> LinsolveEqnT {
  let e = match s.get(idx) {
    Some(e) => e
    None => LinsolveEqn::empty()
  }
  (e.0, c)
}

///|
/// [Linsolve.make_mon i x a s] augments the system [s] with the equation
/// a.x = 0 indexed by i
pub fn Linsolve::make_mon(
  idx : Int32,
  v : Int32,
  c : Int32,
  s : LinsolveSystem,
) -> LinsolveSystem {
  s.insert(idx, (@list.singleton((v, c)), 0))
}

///|
/// [Linsolve.merge s1 s2]: the equation i is s1(i) + s2(i)
pub fn Linsolve::merge(
  s1 : LinsolveSystem,
  s2 : LinsolveSystem,
) -> LinsolveSystem {
  polynomial_map_merge(
    (_, e1, e2) => {
      match (e1, e2) {
        (None, None) => None
        (None, Some(e)) | (Some(e), None) => Some(e)
        (Some(e1), Some(e2)) => Some(LinsolveEqn::add(e1, e2))
      }
    },
    s1,
    s2,
  )
}
