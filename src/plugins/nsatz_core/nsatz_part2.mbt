// Port of plugins/nsatz/nsatz.ml, second part: the certificate and the
// tactic. See nsatz.mbt for the deviations.

///|
/// [remove_zeros lci]
///
///   lq = [cn+m+1 n+m ...cn+m+1 1]
///   lci=[[cn+1 n,...,cn1 1]
///   ...
///   [cn+m n+m-1,...,cn+m 1]]
///
/// removes intermediate polynomials not useful to compute the last one.
fn remove_zeros(
  lci : @list.List[@list.List[IdealPoly[NPoly]]],
) -> @list.List[@list.List[IdealPoly[NPoly]]] {
  let m = lci.length()
  let u = Array::make(m, false)
  fn utiles(k : Int32) -> Unit {
    if k >= m || u[k] {
      ()
    } else {
      u[k] = true
      let lc = lci.nth(k).unwrap()
      lc.eachi((i, c) => if !equal(c, zeroP()) { utiles(i + k + 1) })
    }
  }

  utiles(0)
  let filter = (i : Int32, l : @list.List[IdealPoly[NPoly]]) => {
    let f = (j : Int32) => if m <= i + j + 1 { true } else { u[i + j + 1] }
    if u[i] {
      let kept : Array[IdealPoly[NPoly]] = []
      l.eachi((j, x) => if f(j) { kept.push(x) })
      Some(@list.List(kept))
    } else {
      None
    }
  }
  // [CList.map_filter_i filter lci]
  let lr_arr = []
  lci.eachi((i, l) => if filter(i, l) is Some(x) { lr_arr.push(x) })
  let lr = @list.List(lr_arr)
  info(() => "useless spolynomials: \{m - lr.length()}")
  info(() => "useful spolynomials: \{lr.length()} ")
  lr
}

///|
/// [Printf.sprintf "%10.3f" x]
fn nsatz_fmt_10_3f(x : Double) -> String {
  let neg = x < 0.0
  let ms = ((if neg { -x } else { x }) * 1000.0 + 0.5).floor().to_int64()
  let ip = ms / 1000L
  let fp = ms % 1000L
  let fs = fp.to_string()
  let fs = "0".repeat(3 - fs.length()) + fs
  let s = (if neg { "-" } else { "" }) + ip.to_string() + "." + fs
  let pad = 10 - s.length()
  if pad > 0 {
    " ".repeat(pad) + s
  } else {
    s
  }
}

///|
/// [Unix.gettimeofday ()]
fn nsatz_gettimeofday() -> Double {
  @env.now().to_double() / 1000.0
}

///|
/// [theoremedeszeros metadata nvars lpol p]
fn theoremedeszeros(
  metadata : Metadata,
  nvars : Int32,
  lpol : @list.List[IdealPoly[NPoly]],
  p : IdealPoly[NPoly],
) -> Certificate[NPoly] raise {
  let t1 = nsatz_gettimeofday()
  let m = nvars
  let cert = in_ideal(metadata, m, lpol, p)
  info(() => "time: @[" + nsatz_fmt_10_3f(nsatz_gettimeofday() - t1) + "@]s")
  cert
}

///|
/// [clean_pol lp]: remove zero polynomials and duplicates from the list of
/// polynomials lp. Return (clp, lb) where clp is the reduced list and lb
/// is a list of booleans that has the same size than lp and where true
/// indicates an element that has been removed.
fn clean_pol(
  lp : @list.List[IdealPoly[NPoly]],
) -> (@list.List[IdealPoly[NPoly]], @list.List[Bool]) {
  let t : @hashmap.HashMap[Hashpol[NPoly], Bool] = @hashmap.HashMap(
    [],
    capacity=12,
  )
  let find = (p : IdealPoly[NPoly]) => {
    match t.get(Hashpol(p)) {
      Some(b) => b
      None => {
        t.set(Hashpol(p), true)
        false
      }
    }
  }
  // [aux lp] treats the tail of the list first
  let mut clp = @list.List([])
  let mut lb = @list.List([])
  for p in lp.to_array().rev() {
    if equal(p, zeroP()) || find(p) {
      lb = lb.prepend(true)
    } else {
      clp = clp.prepend(p)
      lb = lb.prepend(false)
    }
  }
  (clp, lb)
}

///|
/// [expand_pol lb lp]: expand the list of polynomials lp putting zeros
/// where the list of booleans lb indicates there is a missing element.
/// Warning: the expansion is relative to the end of the list in reversed
/// order; lp cannot have less elements than lb.
fn expand_pol(
  lb : @list.List[Bool],
  lp : @list.List[IdealPoly[NPoly]],
) -> @list.List[IdealPoly[NPoly]] {
  fn aux(
    lb : @list.List[Bool],
    lp : @list.List[IdealPoly[NPoly]],
  ) -> @list.List[IdealPoly[NPoly]] {
    match lb {
      Empty => lp
      More(true, tail=lb1) => @list.List::cons(zeroP(), aux(lb1, lp))
      More(false, tail=lb1) =>
        match lp {
          Empty => abort("Assert_failure: Nsatz.expand_pol")
          More(p, tail=lp1) => @list.List::cons(p, aux(lb1, lp1))
        }
    }
  }

  aux(lb, lp.rev()).rev()
}

///|
/// [theoremedeszeros_termes lp]
fn theoremedeszeros_termes(
  lp : @list.List[Term],
) -> (Term, Term, @list.List[@list.List[Term]], @list.List[Term]) raise {
  let nvars = lp.fold(init=0, set_nvars_term)
  match lp {
    More(Const(sugarparam), tail=More(Const(nparam), tail=lp)) => {
      let nparam = nparam.to_int()
      match sugarparam.to_int() {
        0 => {
          sinfo("computation without sugar")
          lexico.val = false
        }
        1 => {
          sinfo("computation with sugar")
          lexico.val = false
        }
        2 => {
          sinfo("ordre lexico computation without sugar")
          lexico.val = true
        }
        3 => {
          sinfo("ordre lexico computation with sugar")
          lexico.val = true
        }
        4 => {
          sinfo("computation without sugar, division by pairs")
          lexico.val = false
        }
        5 => {
          sinfo("computation with sugar, division by pairs")
          lexico.val = false
        }
        6 => {
          sinfo("ordre lexico computation without sugar, division by pairs")
          lexico.val = true
        }
        7 => {
          sinfo("ordre lexico computation with sugar, division by pairs")
          lexico.val = true
        }
        _ => @lib.user_err(@lib.str("nsatz: bad parameter"))
      }
      let lvar = @list.List(Array::makei(nvars, i => "x\{i + 1}"))
      let lvar = @list.List([
        "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o",
        "p", "q", "r", "s", "t", "u", "v", "w", "x", "y", "z",
      ]).concat(lvar)
      // for macaulay
      let metadata = { name_var: lvar, }
      let lp = lp.map(t => term_pol_sparse(nvars, nparam, t))
      match lp {
        Empty => abort("Assert_failure: Nsatz.theoremedeszeros_termes")
        More(p, tail=lp1) => {
          let lpol = lp1.rev()
          // preprocessing: we remove zero polynomials and duplicate that are
          // not handled by in_ideal; lb is kept in order to fix the
          // certificate in the post-processing
          let (lpol, lb) = clean_pol(lpol)
          let cert = theoremedeszeros(metadata, nvars, lpol, p)
          sinfo("cert ok")
          let lc = @list.List::cons(cert.last_comb, cert.gb_comb.rev())
          match remove_zeros(lc) {
            Empty => abort("Assert_failure: Nsatz.theoremedeszeros_termes")
            More(lq, tail=lci) => {
              // post-processing: we apply the correction for the last line
              let lq = expand_pol(lb, lq)
              // lci starts with the new polynomials
              let m = nvars
              let c = pol_sparse_to_term(m, polconst(m, cert.coef))
              let r = Pow(Zero, cert.power)
              let lci = lci.rev()
              // post-processing: we apply the correction for the other
              // lines
              let lci = lci.map(l => expand_pol(lb, l))
              let lci = lci.map(l => l.map(p => pol_sparse_to_term(m, p)))
              let lq = lq.map(p => pol_sparse_to_term(m, p))
              info(() => "number of parameters: \{nparam}")
              sinfo("term computed")
              (c, r, lci, lq)
            }
          }
        }
      }
    }
    _ => abort("Assert_failure: Nsatz.theoremedeszeros_termes")
  }
}

///|
/// [nsatz lpol]
fn nsatz(lpol : @kernel.Constr) -> @kernel.Constr raise {
  let lp = parse_request(lpol)
  let (c, r, lci, lq) = theoremedeszeros_termes(lp)
  let res = @list.List::cons(@list.List::cons(c, @list.List::cons(r, lq)), lci)
  let res = res.map(lx => lx.map(mkt_term))
  // [List.fold_right (fun lt r -> ...) res (mkt_app lnil [tlp ()])]
  let init = {
    let a = tlp()
    mkt_app(lnil, [a])
  }
  let mut acc = init
  for lt in res.to_array().rev() {
    let ltterm = {
      let init = {
        let a = mkt_tpexpr_z()
        mkt_app(lnil, [a])
      }
      let mut r = init
      for t in lt.to_array().rev() {
        let a = mkt_tpexpr_z()
        r = mkt_app(lcons, [a, t, r])
      }
      r
    }
    let a = tlp()
    acc = mkt_app(lcons, [a, ltterm, acc])
  }
  let res = acc
  sinfo("term computed")
  res
}

///|
/// [return_term t]
fn return_term(t : @kernel.Constr) -> @engine.Tactic[Unit] raise {
  let args = [tllp(), t]
  let refl = {
    let r = @library.lib_ref("core.eq.refl")
    @engine.constr_of_monomorphic_global(@library.Global::env(), r)
  }
  let a = @kernel.mk_app(refl, args)
  @tactics.generalize(@list.List([a]))
}

///|
/// [nsatz_compute t]
pub fn nsatz_compute(t : @kernel.Constr) -> @engine.Tactic[Unit] raise {
  let lpol = nsatz(t) catch {
    NotInIdeal => @lib.user_err(@lib.str("nsatz cannot solve this problem"))
    e => raise e
  }
  return_term(lpol)
}
