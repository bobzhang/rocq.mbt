// Port of plugins/nsatz/ideal.ml, second part: division of polynomials,
// completion (Buchberger's algorithm with critical pairs) and the
// certificate. See ideal.mbt for the deviations.

// List helpers raising as OCaml's [List] functions.

///|
/// [List.hd]
fn[A] ideal_list_hd(l : @list.List[A]) -> A raise {
  match l {
    More(x, tail=_) => x
    Empty => raise Failure("hd")
  }
}

///|
/// [List.tl]
fn[A] ideal_list_tl(l : @list.List[A]) -> @list.List[A] raise {
  match l {
    More(_, tail=l) => l
    Empty => raise Failure("tl")
  }
}

///|
/// [List.map2] (left to right)
fn[A, B, R] ideal_list_map2(
  f : (A, B) -> R raise?,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[R] raise {
  let out : Array[R] = []
  let mut l1 = l1
  let mut l2 = l2
  while true {
    match (l1, l2) {
      (Empty, Empty) => break
      (More(a, tail=r1), More(b, tail=r2)) => {
        out.push(f(a, b))
        l1 = r1
        l2 = r2
      }
      _ => raise @clib.InvalidArgument("List.map2")
    }
  }
  @list.List(out)
}

///|
/// [List.iter2]
fn[A, B] ideal_list_iter2(
  f : (A, B) -> Unit raise?,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> Unit raise {
  let mut l1 = l1
  let mut l2 = l2
  while true {
    match (l1, l2) {
      (Empty, Empty) => break
      (More(a, tail=r1), More(b, tail=r2)) => {
        f(a, b)
        l1 = r1
        l2 = r2
      }
      _ => raise @clib.InvalidArgument("List.iter2")
    }
  }
}

///|
/// [List.fold_left2]
fn[A, B, R] ideal_list_fold_left2(
  f : (R, A, B) -> R raise?,
  accu : R,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> R raise {
  let mut accu = accu
  let mut l1 = l1
  let mut l2 = l2
  while true {
    match (l1, l2) {
      (Empty, Empty) => break
      (More(a, tail=r1), More(b, tail=r2)) => {
        accu = f(accu, a, b)
        l1 = r1
        l2 = r2
      }
      _ => raise @clib.InvalidArgument("List.fold_left2")
    }
  }
  accu
}

///|
/// [CList.skipn]
fn[A] ideal_list_skipn(n : Int32, l : @list.List[A]) -> @list.List[A] raise {
  let mut n = n
  let mut l = l
  while n != 0 {
    match l {
      Empty => raise Failure("List.skipn")
      More(_, tail=r) => {
        n = n - 1
        l = r
      }
    }
  }
  l
}

// Division of polynomials

///|
/// [table]
priv struct Table[P] {
  hmon : @hashmap.HashMap[Monomial, IdealPoly[P]]?
  /// coefficients of polynomials when written with initial polynomials
  coefpoldep : @hashmap.HashMap[(Int32, Int32), IdealPoly[P]]
  mut nallpol : Int32
  /// list of initial polynomials
  mut allpol : Array[Polynom[P]]
}

///|
/// [pgcdpos a b]
fn[P : PolynomS] pgcdpos(a : P, b : P) -> P raise {
  P::pgcdP(a, b)
}

///|
/// [polynom0]
fn[P] polynom0() -> Polynom[P] {
  { pol: @list.List([]), num: 0, }
}

///|
/// [ppol p]
fn[P] ppol(p : Polynom[P]) -> IdealPoly[P] {
  p.pol
}

///|
/// [lm p]
fn[P] lm(p : Polynom[P]) -> Monomial raise {
  ideal_list_hd(ppol(p)).1
}

///|
/// [new_allpol table p]
fn[P] new_allpol(table : Table[P], p : IdealPoly[P]) -> Polynom[P] {
  table.nallpol = table.nallpol + 1
  if table.nallpol >= table.allpol.length() {
    let extra = Array::make(table.nallpol, polynom0())
    table.allpol = table.allpol + extra
  }
  let p = { pol: p, num: table.nallpol, }
  table.allpol[table.nallpol] = p
  p
}

///|
/// The first [selectdiv m l]: a polynomial of l whose head monomial
/// divides m, else [polynom0].
fn[P] selectdiv_list(
  m : Monomial,
  l : @list.List[Polynom[P]],
) -> Polynom[P] raise {
  match l {
    Empty => polynom0()
    More(q, tail=r) => {
      let m1 = ideal_list_hd(ppol(q)).1
      match Monomial::div_mon_test(m, m1) {
        true => q
        false => selectdiv_list(m, r)
      }
    }
  }
}

///|
/// [div_pol p q a b m]
fn[P : PolynomS] div_pol(
  p : IdealPoly[P],
  q : IdealPoly[P],
  a : P,
  b : P,
  m : Monomial,
) -> IdealPoly[P] {
  plusP(emultP(a, p), mult_t_pol(b, m, q))
}

///|
/// [find_hmon table m] ([None] for [Not_found])
fn[P] find_hmon(table : Table[P], m : Monomial) -> IdealPoly[P]? {
  match table.hmon {
    None => None
    Some(hmon) => hmon.get(m)
  }
}

///|
/// [add_hmon table m q]
fn[P] add_hmon(table : Table[P], m : Monomial, q : IdealPoly[P]) -> Unit {
  match table.hmon {
    None => ()
    Some(hmon) => hmon.set(m, q)
  }
}

///|
/// [selectdiv table m l]
fn[P] selectdiv(
  table : Table[P],
  m : Monomial,
  l : @list.List[Polynom[P]],
) -> IdealPoly[P] raise {
  match find_hmon(table, m) {
    Some(q) => q
    None => {
      let q = selectdiv_list(m, l)
      let q = ppol(q)
      match q {
        Empty => q
        More(_) => {
          add_hmon(table, m, q)
          q
        }
      }
    }
  }
}

///|
/// [div_coef a b]
fn[P : PolynomS] div_coef(a : P, b : P) -> P raise {
  P::divP(a, b)
}

///|
/// [reduce2 table p l]: remainder r of the division of p by polynomials of
/// l, returns (c,r) where c is the coefficient for pseudo-division:
/// c p = sum_i q_i p_i + r.
fn[P : PolynomS] reduce2(
  table : Table[P],
  p : IdealPoly[P],
  l : @list.List[Polynom[P]],
) -> (P, IdealPoly[P]) raise {
  let l = if nouveaux_pol_en_tete { l.rev() } else { l }
  fn reduce(p : IdealPoly[P]) -> (P, IdealPoly[P]) raise {
    match p {
      Empty => (ideal_coef1(), @list.List([]))
      More(t, tail=p1) => {
        let (a, m) = t
        let q = selectdiv(table, m, l)
        match q {
          Empty =>
            if reduire_les_queues {
              let (c, r) = reduce(p1)
              (c, @list.List::cons((P::multP(a, c), m), r))
            } else {
              (ideal_coef1(), p)
            }
          More((b, m1), tail=q1) => {
            let c = pgcdpos(a, b)
            let a1 = div_coef(b, c)
            let b1 = P::oppP(div_coef(a, c))
            let (e, r) = reduce(
              div_pol(p1, q1, a1, b1, Monomial::div_mon(m, m1)),
            )
            (P::multP(a1, e), r)
          }
        }
      }
    }
  }

  let (c, r) = reduce(p)
  (c, r)
}

///|
/// [coefpoldep_find table p q]: coef of q in p = sum_i c_i*q_i.
fn[P] coefpoldep_find(
  table : Table[P],
  p : Polynom[P],
  q : Polynom[P],
) -> IdealPoly[P] {
  match table.coefpoldep.get((p.num, q.num)) {
    Some(c) => c
    None => @list.List([])
  }
}

///|
/// [coefpoldep_set table p q c]
fn[P] coefpoldep_set(
  table : Table[P],
  p : Polynom[P],
  q : Polynom[P],
  c : IdealPoly[P],
) -> Unit {
  table.coefpoldep.set((p.num, q.num), c)
}

///|
/// [reduce2_trace table p l lcp]: keeps trace in coefpoldep; divides
/// without pseudodivisions.
fn[P : PolynomS] reduce2_trace(
  table : Table[P],
  p : IdealPoly[P],
  l : @list.List[Polynom[P]],
  lcp : @list.List[IdealPoly[P]],
) -> (@list.List[IdealPoly[P]], IdealPoly[P]) raise {
  let lp = l
  let l = if nouveaux_pol_en_tete { l.rev() } else { l }
  // returns (lq,r), where r = p + sum(lq)
  fn reduce(
    p : IdealPoly[P],
  ) -> (@list.List[(P, Monomial, IdealPoly[P])], IdealPoly[P]) raise {
    match p {
      Empty => (@list.List([]), @list.List([]))
      More(t, tail=p1) => {
        let (a, m) = t
        let q = selectdiv(table, m, l)
        match q {
          Empty =>
            if reduire_les_queues {
              let (lq, r) = reduce(p1)
              (lq, @list.List::cons((a, m), r))
            } else {
              (@list.List([]), p)
            }
          More((b, m1), tail=q1) => {
            let b1 = P::oppP(div_coef(a, b))
            let m2 = Monomial::div_mon(m, m1)
            let p2 = plusP(p1, mult_t_pol(b1, m2, q1))
            let (lq, r) = reduce(p2)
            (@list.List::cons((b1, m2, q), lq), r)
          }
        }
      }
    }
  }

  let (lq, r) = reduce(p)
  (
    ideal_list_map2(
      (c0, q) => {
        let c = lq.fold(init=c0, (x, t) => {
          let (a, m, s) = t
          if equal(s, ppol(q)) {
            plusP(
              x,
              mult_t_pol(
                a,
                m,
                polconst(Monomial::nvar(m), ideal_coef_of_int(1)),
              ),
            )
          } else {
            x
          }
        })
        c
      },
      lcp,
      lp,
    ),
    r,
  )
}

// Completion

///|
/// [spol0 ps qs]
fn[P : PolynomS] spol0(
  ps : Polynom[P],
  qs : Polynom[P],
) -> (IdealPoly[P], IdealPoly[P], IdealPoly[P]) raise {
  let p = ppol(ps)
  let q = ppol(qs)
  let m = ideal_list_hd(p).1
  let m1 = ideal_list_hd(q).1
  let a = ideal_list_hd(p).0
  let b = ideal_list_hd(q).0
  let p1 = ideal_list_tl(p)
  let q1 = ideal_list_tl(q)
  let c = pgcdpos(a, b)
  let m2 = Monomial::ppcm_mon(m, m1)
  let mm1 = Monomial::div_mon(m2, m)
  let mm2 = Monomial::div_mon(m2, m1)
  fn fsp(p1 : IdealPoly[P], q1 : IdealPoly[P]) -> IdealPoly[P] raise {
    // OCaml evaluates the arguments of [plusP] right to left
    let right = mult_t_pol(P::oppP(div_coef(a, c)), mm2, q1)
    let left = mult_t_pol(div_coef(b, c), mm1, p1)
    plusP(left, right)
  }

  let sp = fsp(p1, q1)
  let p0 = fsp(
    polconst(Monomial::nvar(m), ideal_coef_of_int(1)),
    @list.List([]),
  )
  let q0 = fsp(
    @list.List([]),
    polconst(Monomial::nvar(m), ideal_coef_of_int(1)),
  )
  (sp, p0, q0)
}

///|
/// [etrangers p p1]: the head monomials have no common variable.
fn[P] etrangers(p : IdealPoly[P], p1 : IdealPoly[P]) -> Bool raise {
  let m = ideal_list_hd(p).1
  let m1 = ideal_list_hd(p1).1
  let d = Monomial::nvar(m)
  let mut res = true
  let mut i = 1
  while res && i <= d {
    res = Monomial::repr(m)[i] == 0 || Monomial::repr(m1)[i] == 0
    i = i + 1
  }
  res
}

///|
/// [addS x l]: must be put at the end, otherwise the certificate is wrong.
fn[A] addS(x : A, l : @list.List[A]) -> @list.List[A] {
  l.concat(@list.List([x]))
}

// critical pairs/s-polynomials

///|
/// [CPair.t]: ((i, j), lcm of the head monomials), ordered by [CPair.compare]
/// (the reverse of [compare_mon] on the monomials).
priv struct CPair {
  ij : (Int32, Int32)
  mon : Monomial
}

///|
impl Eq for CPair with fn equal(a, b) {
  Monomial::compare_mon(b.mon, a.mon) == 0
}

///|
/// [CPair.compare]
impl Compare for CPair with fn compare(a, b) {
  Monomial::compare_mon(b.mon, a.mon)
}

///|
/// [Heap.length]
fn heap_length(h : @clib.FunctionalHeap[CPair]) -> Int32 {
  h.fold((_, accu) => accu + 1, 0)
}

///|
/// [Heap.pop]
fn heap_pop(
  h : @clib.FunctionalHeap[CPair],
) -> (CPair, @clib.FunctionalHeap[CPair])? {
  // OCaml evaluates the pair right to left
  let rest = h.remove() catch { @clib.EmptyHeap => return None }
  let max = h.maximum() catch { @clib.EmptyHeap => return None }
  Some((max, rest))
}

///|
/// [ord i j]
fn ord(i : Int32, j : Int32) -> (Int32, Int32) {
  if i < j {
    (i, j)
  } else {
    (j, i)
  }
}

///|
/// [cpair p q accu]
fn[P] cpair(
  p : Polynom[P],
  q : Polynom[P],
  accu : @clib.FunctionalHeap[CPair],
) -> @clib.FunctionalHeap[CPair] raise {
  if etrangers(ppol(p), ppol(q)) {
    accu
  } else {
    // OCaml evaluates the pair right to left
    let mon = Monomial::ppcm_mon(lm(p), lm(q))
    accu.add({ ij: ord(p.num, q.num), mon, })
  }
}

///|
/// [cpairs1 p lq accu]
fn[P] cpairs1(
  p : Polynom[P],
  lq : @list.List[Polynom[P]],
  accu : @clib.FunctionalHeap[CPair],
) -> @clib.FunctionalHeap[CPair] raise {
  lq.fold(init=accu, (r, q) => cpair(p, q, r))
}

///|
/// [cpairs l accu]
fn[P] cpairs(
  l : @list.List[Polynom[P]],
  accu : @clib.FunctionalHeap[CPair],
) -> @clib.FunctionalHeap[CPair] raise {
  match l {
    Empty | More(_, tail=Empty) => accu
    More(p, tail=l) => cpairs(l, cpairs1(p, l, accu))
  }
}

///|
/// [critere3 table ((i,j),m) lp lcp]
fn[P] critere3(
  table : Table[P],
  pair : CPair,
  lp : @list.List[Polynom[P]],
  _lcp : @clib.FunctionalHeap[CPair],
) -> Bool raise {
  let (i, j) = pair.ij
  let m = pair.mon
  lp.any(h => {
    h.num != i &&
    h.num != j &&
    Monomial::div_mon_test(m, lm(h)) &&
    (h.num < j || !(m == Monomial::ppcm_mon(lm(table.allpol[i]), lm(h)))) &&
    (h.num < i || !(m == Monomial::ppcm_mon(lm(table.allpol[j]), lm(h))))
  })
}

///|
/// [infobuch p q]
fn[P] infobuch(
  p : @list.List[Polynom[P]],
  q : @clib.FunctionalHeap[CPair],
) -> Unit {
  info(() => "[\{p.length()},\{heap_length(q)}]")
}

// in lp new polynomials are at the end

///|
/// [certificate]
pub(all) struct Certificate[P] {
  coef : P
  power : Int32
  gb_comb : @list.List[@list.List[IdealPoly[P]]]
  last_comb : @list.List[IdealPoly[P]]
}

///|
/// [current_problem]
priv struct CurrentProblem[P] {
  cur_poly : IdealPoly[P]
  cur_coef : P
}

///|
/// [test_dans_ideal cur_pb table metadata p lp len0]; [Err(cur_pb)] stands
/// for [raise (NotInIdealUpdate cur_pb)].
fn[P : PolynomS] test_dans_ideal(
  cur_pb : CurrentProblem[P],
  table : Table[P],
  metadata : Metadata,
  p : IdealPoly[P],
  lp : @list.List[Polynom[P]],
  len0 : Int32,
) -> Result[Certificate[P], CurrentProblem[P]] raise {
  // Invariant: [lp] is [List.tl (Array.to_list table.allpol)]
  let (c, r) = reduce2(table, cur_pb.cur_poly, lp)
  info(() => "remainder: " + stringPcut(metadata, r))
  let cur_pb = { cur_coef: P::multP(cur_pb.cur_coef, c), cur_poly: r, }
  match r {
    Empty => {
      sinfo("polynomial reduced to 0")
      let lcp = lp.map(_ => @list.List([]))
      let c = cur_pb.cur_coef
      let (lcq, r) = reduce2_trace(table, emultP(c, p), lp, lcp)
      sinfo("r ok")
      info(() => "r: " + stringP(metadata, r))
      info(() => {
        let res = ideal_list_fold_left2(
          (res, cq, q) => plusP(res, multP(cq, ppol(q))),
          emultP(c, p),
          lcq,
          lp,
        )
        "verif sum: " + stringP(metadata, res)
      })
      info(() => "coefficient: " + stringP(metadata, polconst(1, c)))
      let coefficient_multiplicateur = c
      let liste_des_coefficients_intermediaires = {
        let mut accu = @list.List([])
        let mut lp1 = lp.rev()
        while lp1 is More(p, tail=rest) {
          let elt = rest.map(q => coefpoldep_find(table, p, q))
          accu = accu.prepend(elt)
          lp1 = rest
        }
        let lci = accu
        ideal_list_skipn(len0, lci)
      }
      let liste_des_coefficients = lcq.rev_map(cq => {
        emultP(ideal_coef_of_int(-1), cq)
      })
      Ok({
        coef: coefficient_multiplicateur,
        power: 1,
        gb_comb: liste_des_coefficients_intermediaires,
        last_comb: liste_des_coefficients,
      })
    }
    _ => Err(cur_pb)
  }
}

///|
/// [deg_hom p]
fn[P] deg_hom(p : IdealPoly[P]) -> Int32 {
  match p {
    Empty => -1
    More((_, m), tail=_) => Monomial::deg(m)
  }
}

///|
/// [pbuchf table metadata cur_pb homogeneous (lp, lpc) p]; [Err(cur_pb)]
/// stands for [raise (NotInIdealUpdate cur_pb)].
fn[P : PolynomS] pbuchf(
  table : Table[P],
  metadata : Metadata,
  cur_pb : CurrentProblem[P],
  homogeneous : Bool,
  lp_lpc : (@list.List[Polynom[P]], @clib.FunctionalHeap[CPair]),
  p : IdealPoly[P],
) -> Result[Certificate[P], CurrentProblem[P]] raise {
  // Invariant: [lp] is [List.tl (Array.to_list table.allpol)]
  sinfo("computation of the Groebner basis")
  match table.hmon {
    None => ()
    Some(hmon) => hmon.clear()
  }
  let (lp, lpc) = lp_lpc
  let len0 = lp.length()
  // the local tail-recursive [pbuchf cur_pb (lp, lpc)]
  let mut cur_pb = cur_pb
  let mut lp = lp
  let mut lpc = lpc
  while true {
    infobuch(lp, lpc)
    match heap_pop(lpc) {
      None => return test_dans_ideal(cur_pb, table, metadata, p, lp, len0)
      Some((pair, lpc2)) => {
        let (i, j) = pair.ij
        if critere3(table, pair, lp, lpc2) {
          sinfo("c")
          lpc = lpc2
          continue
        }
        let (a0, p0, q0) = spol0(table.allpol[i], table.allpol[j])
        if homogeneous &&
          !(a0 is Empty) &&
          deg_hom(a0) > deg_hom(cur_pb.cur_poly) {
          sinfo("h")
          lpc = lpc2
          continue
        }
        match reduce2(table, a0, lp) {
          (_, Empty) => {
            sinfo("0")
            lpc = lpc2
          }
          (ca, More(_)) => {
            let map = (q : Polynom[P]) => {
              let r = if q.num == i {
                p0
              } else if q.num == j {
                q0
              } else {
                @list.List([])
              }
              emultP(ca, r)
            }
            let lcp = lp.map(map)
            let (lca, a0) = reduce2_trace(table, emultP(ca, a0), lp, lcp)
            let a = new_allpol(table, a0)
            ideal_list_iter2((c, q) => coefpoldep_set(table, a, q, c), lca, lp)
            let a0 = a
            info(() => "new polynomial: " + stringPcut(metadata, ppol(a0)))
            let nlp = addS(a0, lp)
            match test_dans_ideal(cur_pb, table, metadata, p, nlp, len0) {
              Ok(cert) => return Ok(cert)
              Err(cur_pb1) => {
                let newlpc = cpairs1(a0, lp, lpc2)
                cur_pb = cur_pb1
                lp = nlp
                lpc = newlpc
              }
            }
          }
        }
      }
    }
  }
  abort("unreachable")
}

///|
/// [is_homogeneous p]
fn[P] is_homogeneous(p : IdealPoly[P]) -> Bool {
  match p {
    Empty => true
    More((_, m), tail=p1) => {
      let d = Monomial::deg(m)
      p1.all(t => Monomial::deg(t.1) == d)
    }
  }
}

///|
/// [in_ideal metadata d lp p] returns
///   c
///   lp = [pn;...;p1]
///   p
///   lci = [[a(n+1,n);...;a(n+1,1)];
///          [a(n+2,n+1);...;a(n+2,1)];
///          ...
///          [a(n+m,n+m-1);...;a(n+m,1)]]
///   lc = [qn+m; ... q1]
/// such that
///   c*p = sum qi*pi
/// where pn+k = a(n+k,n+k-1)*pn+k-1 + ... + a(n+k,1)* p1
pub fn[P : PolynomS] in_ideal(
  metadata : Metadata,
  d : Int32,
  lp : @list.List[IdealPoly[P]],
  p : IdealPoly[P],
) -> Certificate[P] raise {
  let table : Table[P] = {
    hmon: None,
    coefpoldep: @hashmap.HashMap([], capacity=51),
    nallpol: 0,
    allpol: Array::make(1000, polynom0()),
  }
  let homogeneous = @list.List::cons(p, lp).all(is_homogeneous)
  if homogeneous {
    sinfo("homogeneous polynomials")
  }
  info(() => "p: " + stringPcut(metadata, p))
  info(() => {
    "lp:\n" + lp.fold(init="", (r, p) => r + stringPcut(metadata, p) + "\n")
  })
  let lp = lp.map(c => new_allpol(table, c))
  lp.each(p => coefpoldep_set(table, p, p, polconst(d, ideal_coef_of_int(1))))
  let cur_pb = { cur_poly: p, cur_coef: ideal_coef1(), }
  let cert = match
    pbuchf(
      table,
      metadata,
      cur_pb,
      homogeneous,
      (lp, @clib.FunctionalHeap::empty()),
      p,
    ) {
    Ok(cert) => cert
    Err(cur_pb) =>
      match
        pbuchf(
          table,
          metadata,
          cur_pb,
          homogeneous,
          (lp, cpairs(lp, @clib.FunctionalHeap::empty())),
          p,
        ) {
        Ok(cert) => cert
        Err(_) => raise NotInIdeal
      }
  }
  sinfo("computed")
  cert
}
