// Port of plugins/ltac2/tac2print.ml (continued): raw terms, toplevel
// commands, syntax classes and values. See tac2print.mbt for the
// deviations.

// Raw datas -----------------------------------------------------------------

///|
/// [pr_relid pr r]
fn[A] t2print_pr_relid(
  pr : (A) -> @lib.Pp raise?,
  r : OrRelid[A],
) -> @lib.Pp raise? {
  match r {
    AbsKn(x) => pr(x)
    RelId(qid) => @library.pr_qualid(qid)
  }
}

///|
/// [swap_tuple_relid]
fn[A] t2print_swap_tuple_relid(
  r : OrRelid[OrTuple[A]],
) -> OrTuple[OrRelid[A]] {
  match r {
    RelId(x) => Other(RelId(x))
    AbsKn(Tuple(n)) => Tuple(n)
    AbsKn(Other(x)) => Other(AbsKn(x))
  }
}

///|
/// [pr_rawtype_gen lvl t]
fn t2print_pr_rawtype_gen(lvl : TypLevel, t : RawTypexpr) -> @lib.Pp raise {
  match t.v {
    CTypVar(Anonymous) => @lib.str("_")
    CTypVar(Name(id)) => @lib.str("'") + @lib.str(id)
    CTypArrow(t1, t2) => {
      let paren = match lvl {
        T5_r => t2print_noparen
        T5_l | T2 | T1 | T0 => t2print_paren
      }
      let pp2 = t2print_pr_rawtype_gen(T5_r, t2)
      let pp1 = t2print_pr_rawtype_gen(T5_l, t1)
      paren(pp1 + @lib.spc() + @lib.str("->") + @lib.spc() + pp2)
    }
    CTypRef(kn, args) =>
      match t2print_swap_tuple_relid(kn) {
        Tuple(n) => {
          if n != args.length() {
            @lib.anomaly(@lib.str("Incorrect tuple."), loc?=t.loc)
          }
          if n == 0 {
            @library.pr_qualid(shortest_qualid_of_type(t2print_t_unit))
          } else {
            let paren = match lvl {
              T5_r | T5_l => t2print_noparen
              T2 | T1 | T0 => t2print_paren
            }
            paren(
              t2print_prlist_with_sep(
                () => @lib.str(" * "),
                t => t2print_pr_rawtype_gen(T2, t),
                args,
              ),
            )
          }
        }
        Other(kn) => {
          let ppkn = t2print_pr_relid(pr_typref, kn)
          match args {
            Empty => ppkn
            More(arg, tail=Empty) => {
              let paren = match lvl {
                T5_r | T5_l | T2 | T1 => t2print_noparen
                T0 => t2print_paren
              }
              paren(t2print_pr_rawtype_gen(T1, arg) + @lib.spc() + ppkn)
            }
            _ => {
              let paren = match lvl {
                T5_r | T5_l | T2 | T1 => t2print_noparen
                T0 => t2print_paren
              }
              paren(
                @lib.surround(
                  t2print_prlist_with_sep(
                    @lib.pr_comma,
                    t => t2print_pr_rawtype_gen(lvl, t),
                    args,
                  ),
                ) +
                @lib.spc() +
                ppkn,
              )
            }
          }
        }
      }
  }
}

///|
/// [ids_of_pattern accu pat]
pub fn ids_of_pattern(
  accu : @sorted_set.SortedSet[String],
  pat : RawPatexpr,
) -> @sorted_set.SortedSet[String] {
  match pat.v {
    CPatVar(Anonymous) | CPatAtm(_) => accu
    CPatVar(Name(id)) => accu.insert(id)
    CPatAs(p, id) => ids_of_pattern(accu.insert(id.v), p)
    CPatRef(_, pl) | CPatOr(pl) => pl.fold(init=accu, ids_of_pattern)
    CPatCnv(pat, _) => ids_of_pattern(accu, pat)
    CPatRecord(pats) =>
      pats.fold(init=accu, (accu, p) => ids_of_pattern(accu, p.1))
  }
}

///|
/// [pr_rawpat_gen lvl p]
fn t2print_pr_rawpat_gen(lvl : ExpLevel, p : RawPatexpr) -> @lib.Pp raise {
  match p.v {
    CPatVar(x) => t2print_pr_name(x)
    CPatAtm(a) => t2print_pr_atom(a)
    CPatRef(AbsKn(Tuple(n)), pats) => {
      if n != pats.length() {
        @lib.anomaly(@lib.str("Incorrect tuple."), loc?=p.loc)
      }
      @lib.str("(") +
      t2print_prlist_with_sep(
        @lib.pr_comma,
        p => t2print_pr_rawpat_gen(E1, p),
        pats,
      ) +
      @lib.str(")")
    }
    CPatRef(RelId(r), pats) => {
      let paren = match lvl {
        E0 => t2print_paren
        E1 | E2 | E3 | E4 | E5 => t2print_noparen
      }
      let pppats = t2print_pr_sequence(p => t2print_pr_rawpat_gen(E0, p), pats)
      paren(@lib.hov(0, @library.pr_qualid(r) + @lib.spc() + pppats))
    }
    CPatRef(AbsKn(Other(kn)), pats) => {
      fn factorize(
        accu : @list.List[RawPatexpr],
        pat : RawPatexpr,
      ) -> (@list.List[RawPatexpr], RawPatexpr?) raise {
        match pat.v {
          CPatRef(AbsKn(Other(kn)), pats) if kn == t2print_c_nil => {
            if !pats.is_empty() {
              @lib.anomaly(@lib.str("Incorrect list pattern."), loc?=p.loc)
            }
            (accu, None)
          }
          CPatRef(AbsKn(Other(kn)), pats) if kn == t2print_c_cons => {
            let (hd, tl) = match pats {
              More(hd, tail=More(tl, tail=Empty)) => (hd, tl)
              _ => @lib.anomaly(@lib.str("Incorrect list pattern."), loc?=p.loc)
            }
            factorize(accu.prepend(hd), tl)
          }
          _ => (accu, Some(pat))
        }
      }

      match factorize(@list.List([]), p) {
        (pats, None) =>
          @lib.hov(
            2,
            @lib.str("[") +
            t2print_prlist_with_sep(
              @lib.pr_semicolon,
              p => t2print_pr_rawpat_gen(E4, p),
              pats.rev(),
            ) +
            @lib.str("]"),
          )
        (More(_) as pats, Some(rest)) => {
          let paren = match lvl {
            E0 | E1 | E2 => t2print_paren
            E3 | E4 | E5 => t2print_noparen
          }
          let pr_cons = () => @lib.spc() + @lib.str("::") + @lib.spc()
          paren(
            @lib.hov(
              2,
              t2print_prlist_with_sep(
                pr_cons,
                p => t2print_pr_rawpat_gen(E1, p),
                pats.prepend(rest).rev(),
              ),
            ),
          )
        }
        (Empty, Some(p_)) => {
          guard physical_equal(p, p_) else {
            abort("Tac2print.pr_rawpat_gen: assertion failed")
          }
          if pats.is_empty() {
            pr_constructor(kn)
          } else {
            let paren = match lvl {
              E0 => t2print_paren
              E1 | E2 | E3 | E4 | E5 => t2print_noparen
            }
            let pppats = t2print_pr_sequence(
              p => t2print_pr_rawpat_gen(E0, p),
              pats,
            )
            paren(@lib.hov(0, pr_constructor(kn) + @lib.spc() + pppats))
          }
        }
      }
    }
    CPatRecord(pats) => {
      let pr_field = (f : (OrRelid[@kernel.KerName], RawPatexpr)) => {
        let (proj, p) = f
        let ppp = t2print_pr_rawpat_gen(E1, p)
        t2print_pr_relid(pr_projection, proj) +
        @lib.spc() +
        @lib.str(":=") +
        @lib.spc() +
        ppp
      }
      @lib.hov(
        0,
        @lib.str("{") +
        @lib.spc() +
        t2print_prlist_with_sep(@lib.pr_semicolon, pr_field, pats) +
        @lib.spc() +
        @lib.str("}"),
      )
    }
    CPatCnv(pat, t) => {
      let paren = match lvl {
        E0 => t2print_paren
        E1 | E2 | E3 | E4 | E5 => t2print_noparen
      }
      let ppt = t2print_pr_rawtype_gen(T5_l, t)
      let pppat = t2print_pr_rawpat_gen(E5, pat)
      paren(pppat + @lib.spc() + @lib.str(":") + @lib.spc() + ppt)
    }
    CPatOr(pats) => {
      let paren = match lvl {
        E0 => t2print_paren
        E1 | E2 | E3 | E4 | E5 => t2print_noparen
      }
      paren(
        @lib.hv(
          0,
          t2print_prlist_with_sep(
            () => @lib.spc() + @lib.str("|") + @lib.spc(),
            p => t2print_pr_rawpat_gen(E1, p),
            pats,
          ),
        ),
      )
    }
    CPatAs(p, x) => {
      let paren = match lvl {
        E0 => t2print_paren
        E1 | E2 | E3 | E4 | E5 => t2print_noparen
      }
      let ppp = t2print_pr_rawpat_gen(E1, p)
      paren(
        @lib.hv(
          0,
          ppp + @lib.spc() + @lib.str("as") + @lib.spc() + @lib.str(x.v),
        ),
      )
    }
  }
}

///|
/// [base_internal_ty_ident] (XXX in principle we could have collisions
/// with user names)
let t2print_base_internal_ty_ident : String = "__α"

///|
/// The local [pr_rawexpr] of [pr_rawexpr_gen].
fn t2print_pr_rawexpr(
  lvl : ExpLevel,
  avoid : @sorted_set.SortedSet[String],
  c : RawTacexpr,
) -> @lib.Pp raise {
  let loc = c.loc
  match c.v {
    CTacAtm(a) => t2print_pr_atom(a)
    CTacRef(RelId(qid)) => @library.pr_qualid(qid)
    CTacRef(AbsKn(TacConstant(r))) => pr_tacref(avoid, r)
    CTacRef(AbsKn(TacAbbrev(_) as r)) =>
      @library.pr_qualid(shortest_qualid_of_ltac(avoid, r))
    CTacCst(RelId(qid)) => @library.pr_qualid(qid)
    CTacCst(AbsKn(Tuple(0))) => @lib.str("()")
    CTacCst(AbsKn(Tuple(_))) => @lib.anomaly(@lib.str("Incorrect tuple."), loc?)
    CTacCst(AbsKn(Other(kn))) if t2print_c_nil == kn => @lib.str("[]")
    CTacCst(AbsKn(Other(kn))) => pr_constructor(kn)
    CTacFun(pats, c) => {
      let avoid = pats.fold(init=avoid, ids_of_pattern)
      let pats = t2print_pr_sequence(p => t2print_pr_rawpat_gen(E0, p), pats)
      let paren = match lvl {
        E0 | E1 | E2 | E3 | E4 => t2print_paren
        E5 => t2print_noparen
      }
      let ppc = t2print_pr_rawexpr(E5, avoid, c)
      paren(
        @lib.hov(
          0,
          @lib.hov(2, @lib.str("fun") + @lib.spc() + pats) +
          @lib.spc() +
          @lib.str("=>") +
          @lib.spc() +
          ppc,
        ),
      )
    }
    CTacApp({ v: CTacCst(AbsKn(Tuple(0))), .. }, args) => {
      let paren = match lvl {
        E0 => t2print_paren
        E1 | E2 | E3 | E4 | E5 => t2print_noparen
      }
      let ppargs = t2print_pr_sequence(
        e => t2print_pr_rawexpr(E0, avoid, e),
        args,
      )
      paren(@lib.hov(0, @lib.str("()") + @lib.spc() + ppargs))
    }
    CTacApp({ v: CTacCst(AbsKn(Tuple(n))), .. }, args) => {
      if n != args.length() {
        @lib.anomaly(@lib.str("Incorrect tuple."), loc?)
      }
      @lib.surround(
        t2print_prlist_with_sep(
          @lib.pr_comma,
          e => t2print_pr_rawexpr(E1, avoid, e),
          args,
        ),
      )
    }
    CTacApp({ v: CTacCst(AbsKn(Other(kn))), .. }, _) if kn == t2print_c_cons => {
      fn factorize(
        accu : @list.List[RawTacexpr],
        c : RawTacexpr,
      ) -> (@list.List[RawTacexpr], RawTacexpr?) raise {
        match c.v {
          CTacCst(AbsKn(Other(kn))) if t2print_c_nil == kn => (accu, None)
          CTacApp({ v: CTacCst(AbsKn(Other(kn))), .. }, args) if kn ==
            t2print_c_cons => {
            let (hd, tl) = match args {
              More(hd, tail=More(tl, tail=Empty)) => (hd, tl)
              _ => @lib.anomaly(@lib.str("Incorrect list."), loc?)
            }
            factorize(accu.prepend(hd), tl)
          }
          _ => (accu, Some(c))
        }
      }

      match factorize(@list.List([]), c) {
        (l, None) =>
          @lib.hov(
            2,
            @lib.str("[") +
            t2print_prlist_with_sep(
              @lib.pr_semicolon,
              e => t2print_pr_rawexpr(E4, avoid, e),
              l.rev(),
            ) +
            @lib.str("]"),
          )
        (l, Some(rest)) => {
          let paren = match lvl {
            E0 | E1 | E2 => t2print_paren
            E3 | E4 | E5 => t2print_noparen
          }
          let pr_cons = () => @lib.spc() + @lib.str("::") + @lib.spc()
          paren(
            @lib.hov(
              2,
              t2print_prlist_with_sep(
                pr_cons,
                e => t2print_pr_rawexpr(E1, avoid, e),
                l.prepend(rest).rev(),
              ),
            ),
          )
        }
      }
    }
    CTacApp(hd, args) => {
      let paren = match lvl {
        E0 => t2print_paren
        E1 | E2 | E3 | E4 | E5 => t2print_noparen
      }
      let ppargs = t2print_pr_sequence(
        e => t2print_pr_rawexpr(E0, avoid, e),
        args,
      )
      let pphd = t2print_pr_rawexpr(E0, avoid, hd)
      paren(@lib.hov(0, pphd + @lib.spc() + ppargs))
    }
    CTacSyn(_) => @lib.str("<notation>") // TODO
    CTacLet(isrec, bnd, e) => {
      let paren = match lvl {
        E0 | E1 | E2 | E3 | E4 => t2print_paren
        E5 => t2print_noparen
      }
      let pprec = if isrec {
        @lib.str("rec") + @lib.spc()
      } else {
        @lib.mt()
      }
      let avoidbnd = bnd.fold(init=avoid, (avoid, b) => ids_of_pattern(
        avoid,
        b.0,
      ))
      let pr_bnd = (b : (RawPatexpr, RawTacexpr)) => {
        let (pat, e) = b
        let avoid = if isrec { avoidbnd } else { avoid }
        let ppe = t2print_pr_rawexpr(E5, avoid, e)
        let pppat = t2print_pr_rawpat_gen(E0, pat)
        @lib.hov(
          -2 - (if isrec { 4 } else { 0 }),
          pppat + @lib.str(" :=") + @lib.spc() + @lib.hov(2, ppe),
        )
      }
      let bnd = t2print_prlist_with_sep(
        () => @lib.spc() + @lib.str("with "),
        pr_bnd,
        bnd,
      )
      let ppe = t2print_pr_rawexpr(E5, avoidbnd, e)
      paren(
        @lib.v(
          0,
          @lib.hov(
            0,
            @lib.v(0, @lib.str("let ") + pprec + bnd) +
            @lib.spc() +
            @lib.str("in"),
          ) +
          @lib.spc(),
        ) +
        ppe,
      )
    }
    CTacCnv(e, t) => {
      let ppt = t2print_pr_rawtype_gen(T5_l, t)
      let ppe = t2print_pr_rawexpr(E5, avoid, e)
      t2print_paren(ppe + @lib.spc() + @lib.str(":") + @lib.spc() + ppt)
    }
    CTacSeq(e1, e2) => {
      let paren = match lvl {
        E0 | E1 | E2 | E3 | E4 => t2print_paren
        E5 => t2print_noparen
      }
      let pp2 = t2print_pr_rawexpr(E4, avoid, e2)
      let pp1 = t2print_pr_rawexpr(E4, avoid, e1)
      paren(pp1 + @lib.str(";") + @lib.spc() + pp2)
    }
    CTacIft(b, e1, e2) => {
      let paren = match lvl {
        E0 | E1 | E2 | E3 | E4 => t2print_paren
        E5 => t2print_noparen
      }
      let pp2 = t2print_pr_rawexpr(E5, avoid, e2)
      let pp1 = t2print_pr_rawexpr(E5, avoid, e1)
      let ppb = t2print_pr_rawexpr(E5, avoid, b)
      paren(
        @lib.str("if") +
        @lib.spc() +
        ppb +
        @lib.spc() +
        @lib.str("then") +
        @lib.spc() +
        pp1 +
        @lib.spc() +
        @lib.str("else") +
        @lib.spc() +
        pp2,
      )
    }
    CTacCse(e, brs) => {
      let pr_one_branch = (b : (RawPatexpr, RawTacexpr)) => {
        let (pat, br) = b
        let avoid = ids_of_pattern(avoid, pat)
        let ppbr = t2print_pr_rawexpr(E5, avoid, br)
        let pppat = t2print_pr_rawpat_gen(E5, pat)
        @lib.hov(
          4,
          @lib.str("|") +
          @lib.spc() +
          @lib.hov(0, pppat + @lib.spc() + @lib.str("=>")) +
          @lib.spc() +
          @lib.hov(2, ppbr),
        )
      }
      let brs = t2print_prlist_with_sep(@lib.spc, pr_one_branch, brs)
      let ppe = t2print_pr_rawexpr(E5, avoid, e)
      @lib.v(
        0,
        @lib.hv(
          0,
          @lib.str("match") + @lib.spc() + ppe + @lib.spc() + @lib.str("with"),
        ) +
        @lib.spc() +
        brs +
        @lib.spc() +
        @lib.str("end"),
      )
    }
    CTacRec(def, fields) => {
      let def = match def {
        None => @lib.mt()
        Some(def) =>
          t2print_pr_rawexpr(E0, avoid, def) +
          @lib.spc() +
          @lib.str("with") +
          @lib.spc()
      }
      let pr_field = (f : (OrRelid[@kernel.KerName], RawTacexpr)) => {
        let (proj, e) = f
        let ppe = t2print_pr_rawexpr(E1, avoid, e)
        t2print_pr_relid(pr_projection, proj) +
        @lib.spc() +
        @lib.str(":=") +
        @lib.spc() +
        ppe
      }
      @lib.hov(
        2,
        @lib.str("{") +
        @lib.spc() +
        def +
        t2print_prlist_with_sep(@lib.pr_semicolon, pr_field, fields) +
        @lib.str("}"),
      )
    }
    CTacPrj(e, p) => {
      let ppp = t2print_pr_relid(pr_projection, p)
      let ppe = t2print_pr_rawexpr(E0, avoid, e)
      @lib.hov(0, ppe + @lib.str(".") + t2print_paren(ppp))
    }
    CTacSet(e1, p, e2) => {
      let pp2 = t2print_pr_rawexpr(E1, avoid, e2)
      let ppp = t2print_pr_relid(pr_projection, p)
      let pp1 = t2print_pr_rawexpr(E0, avoid, e1)
      @lib.hov(
        0,
        pp1 +
        @lib.str(".") +
        t2print_paren(ppp) +
        @lib.spc() +
        @lib.str(":=") +
        @lib.spc() +
        pp2,
      )
    }
    CTacExt(arg) => {
      let obj = interp_ml_object_id(arg.tag_id(), arg.tag_repr())
      let env = @library.Global::env()
      let sigma = @engine.EvarMap::from_env(env)
      (obj.ml_raw_print)(env, sigma, arg)
    }
    CTacGlb(prms, args, body, ty) => {
      let mut avoid = avoid
      let tynames : Array[String] = []
      for _ in 0..<prms {
        let na = @engine.next_ident_away(t2print_base_internal_ty_ident, avoid)
        avoid = avoid.insert(na)
        tynames.push(na)
      }
      let avoid = avoid
      let tynames = (i : Int) => tynames[i]
      let pr_arg = (a : (@kernel.Name, RawTacexpr, GlbTypexpr[Int]?)) => {
        let (pat, arg, ty) = a
        let bnd = match ty {
          Some(ty) => {
            let ppty = pr_glbtype_gen(tynames, T5_l, ty)
            t2print_paren(
              t2print_pr_name(pat) +
              @lib.spc() +
              @lib.str(":") +
              @lib.spc() +
              ppty,
            )
          }
          None => t2print_pr_name(pat)
        }
        let pparg = t2print_pr_rawexpr(E5, avoid, arg)
        @lib.hov(-2, bnd + @lib.str(" :=") + @lib.spc() + @lib.hov(2, pparg))
      }
      let paren = match lvl {
        E0 | E1 | E2 | E3 | E4 => t2print_paren
        E5 => t2print_noparen
      }
      let bnd = t2print_prlist_with_sep(
        () => @lib.spc() + @lib.str("with "),
        pr_arg,
        args,
      )
      let ppty = pr_glbtype_gen(tynames, T5_l, ty)
      let ppbody = pr_glbexpr_gen(E5, avoid~, body)
      paren(
        @lib.v(
          0,
          @lib.hov(
            0,
            @lib.v(0, @lib.str("let ") + bnd) + @lib.spc() + @lib.str("in"),
          ) +
          @lib.spc(),
        ) +
        ppbody +
        @lib.spc() +
        @lib.str(":") +
        ppty,
      )
    }
  }
}

///|
/// [pr_rawexpr_gen lvl ~avoid c]
pub fn pr_rawexpr_gen(
  lvl : ExpLevel,
  avoid~ : @sorted_set.SortedSet[String],
  e : RawTacexpr,
) -> @lib.Pp raise {
  @lib.hov(0, t2print_pr_rawexpr(lvl, avoid, e))
}

///|
/// [pr_mutflag ismut]
fn t2print_pr_mutflag(ismut : Bool) -> @lib.Pp {
  if ismut {
    @lib.str("mutable ")
  } else {
    @lib.mt()
  }
}

///|
/// [pr_isrec isrec]
fn t2print_pr_isrec(isrec : Bool) -> @lib.Pp {
  if isrec {
    @lib.str("rec ")
  } else {
    @lib.mt()
  }
}

///|
/// [pr_one_strval ~isrec (na, e)]
fn t2print_pr_one_strval(
  isrec~ : Bool,
  v : (@vernac.Lname, RawTacexpr),
) -> @lib.Pp raise {
  let (na, e) = v
  let avoid = match na.v {
    Anonymous => @sorted_set.SortedSet::empty()
    Name(id) =>
      if isrec {
        @sorted_set.SortedSet::singleton(id)
      } else {
        @sorted_set.SortedSet::empty()
      }
  }
  let ppe = pr_rawexpr_gen(E5, avoid~, e)
  @printing.pr_lname(na) + @lib.str(" :=") + @lib.spc() + ppe
}

///|
/// [pr_one_strtyp (qid, redef, (params, v))] (XXX boxing can probably be
/// improved, current output is not great (try -beautify on Ltac2.Std to
/// see))
fn t2print_pr_one_strtyp(
  t : (@library.Qualid, Bool, RawQuantTypedef),
) -> @lib.Pp raise {
  let (qid, redef, (params, v)) = t
  let ppparams = match params {
    Empty => @lib.mt()
    More(x, tail=Empty) => @printing.pr_lident(x) + @lib.spc()
    _ =>
      @lib.surround(@lib.prlist_with_sep(@lib.pr_comma, @printing.pr_lident, params)) +
      @lib.spc()
  }
  let ppredef = if redef {
    @lib.str(" ::=") + @lib.spc()
  } else {
    @lib.str(" :=") + @lib.spc()
  }
  let ppv = match v {
    CTydDef(None) => @lib.mt()
    CTydDef(Some(typ)) => ppredef + t2print_pr_rawtype_gen(T5_r, typ)
    CTydAlg(Empty) => ppredef + @lib.str("[ ]")
    CTydAlg(ctors) => {
      let pr_one_ctor = (c : (
        @vernac.VernacFlags,
        @vernac.Lident,
        @list.List[RawTypexpr],
      )) => {
        let (atts, na, typs) = c
        let pptyps = if typs.is_empty() {
          @lib.mt()
        } else {
          @lib.spc() +
          @lib.surround(
            t2print_prlist_with_sep(
              @lib.pr_comma,
              t => t2print_pr_rawtype_gen(T5_r, t),
              typs,
            ),
          )
        }
        @lib.hov(2, @vernac.pr_vernac_attributes(atts) + @lib.str(na.v) + pptyps)
      }
      let ppctors = match ctors {
        Empty => @lib.str("[ ]")
        More(c, tail=Empty) => {
          let ppc = pr_one_ctor(c)
          @lib.str("[") + @lib.spc() + ppc + @lib.spc() + @lib.str("]")
        }
        _ =>
          @lib.hv(
            0,
            @lib.str("[") +
            @lib.spc() +
            t2print_prlist_with_sep(
              @lib.spc,
              c => @lib.str("| ") + pr_one_ctor(c),
              ctors,
            ) +
            @lib.spc() +
            @lib.str("]"),
          )
      }
      ppredef + ppctors
    }
    CTydRec(fields) => {
      let pr_one_field = (f : (String, Bool, RawTypexpr)) => {
        let (id, ismut, typ) = f
        let pptyp = t2print_pr_rawtype_gen(T5_r, typ)
        @lib.hov(
          2,
          t2print_pr_mutflag(ismut) +
          @lib.str(id) +
          @lib.str(" :") +
          @lib.spc() +
          pptyp +
          @lib.str(";"),
        ) +
        @lib.spc()
      }
      ppredef +
      @lib.hv(
        2,
        @lib.str("{") +
        @lib.spc() +
        t2print_prlist_with_sep(@lib.mt, pr_one_field, fields) +
        @lib.str("}"),
      )
    }
    CTydOpn => ppredef + @lib.str("[ .. ]")
  }
  @lib.hov(0, ppparams + @library.pr_qualid(qid) + ppv)
}

///|
/// [pr_strexpr e]: prints the main commands, without the "Ltac2" prefix.
pub fn pr_strexpr(e : Strexpr) -> @lib.Pp raise {
  match e {
    StrVal(ismut, isrec, vals) =>
      t2print_pr_mutflag(ismut) +
      t2print_pr_isrec(isrec) +
      t2print_prlist_with_sep(
        () => @lib.spc() + @lib.str("with "),
        v => t2print_pr_one_strval(isrec~, v),
        vals,
      )
    StrTyp(isrec, typs) =>
      @lib.str("Type ") +
      t2print_pr_isrec(isrec) +
      @lib.hv(
        0,
        t2print_prlist_with_sep(
          () => @lib.spc() + @lib.str("with "),
          t2print_pr_one_strtyp,
          typs,
        ),
      )
    StrPrm(id, typ, v) => {
      let pptyp = t2print_pr_rawtype_gen(T5_r, typ)
      @lib.str("@external ") +
      @printing.pr_lident(id) +
      @lib.spc() +
      @lib.str(": ") +
      @lib.hov(0, pptyp) +
      @lib.spc() +
      @lib.hov(
        2,
        @lib.str(":= ") +
        @lib.qstring(v.mltac_plugin) +
        @lib.spc() +
        @lib.qstring(v.mltac_tactic),
      )
    }
    StrMut(qid, asna, e) => {
      let avoid = match asna {
        None => @sorted_set.SortedSet::empty()
        Some(asid) => @sorted_set.SortedSet::singleton(asid.v)
      }
      let ppe = pr_rawexpr_gen(E5, avoid~, e)
      @lib.str("Set ") +
      @library.pr_qualid(qid) +
      @lib.pr_opt(asid => @lib.str("as ") + @printing.pr_lident(asid), asna) +
      @lib.spc() +
      @lib.hov(2, @lib.str(":= ") + ppe)
    }
  }
}

///|
/// [pr_syntax_class s]
pub fn pr_syntax_class(s : Sexpr) -> @lib.Pp {
  match s {
    SexprStr(s) => @lib.qstring(s.v)
    SexprInt(n) => @lib.int(n.v)
    SexprRec(_, na, args) => {
      let na = match na.v {
        None => @lib.str("_")
        Some(id) => @library.pr_qualid(id)
      }
      let ppargs = if args.is_empty() {
        @lib.mt()
      } else {
        @lib.str("(") +
        @lib.prlist_with_sep(() => @lib.str(", "), pr_syntax_class, args) +
        @lib.str(")")
      }
      na + ppargs
    }
  }
}

// Toplevel printers ---------------------------------------------------------

///|
/// [subst_type subst t] (the private one of Tac2print).
fn[A] t2print_subst_type(
  subst : Array[GlbTypexpr[A]],
  t : GlbTypexpr[Int],
) -> GlbTypexpr[A] raise {
  match t {
    GTypVar(id) => {
      guard id >= 0 && id < subst.length() else {
        raise @clib.InvalidArgument("index out of bounds")
      }
      subst[id]
    }
    GTypArrow(t1, t2) => {
      let t2 = t2print_subst_type(subst, t2)
      let t1 = t2print_subst_type(subst, t1)
      GTypArrow(t1, t2)
    }
    GTypRef(qid, args) =>
      GTypRef(qid, args.map(t => t2print_subst_type(subst, t)))
  }
}

///|
/// [unfold kn args]
fn[A] t2print_unfold(
  kn : @kernel.KerName,
  args : @list.List[GlbTypexpr[A]],
) -> GlbTypexpr[A]? raise {
  let (_, def) = interp_type(kn)
  match def {
    GTydDef(Some(def)) => {
      let args = args.to_array()
      Some(t2print_subst_type(args, def))
    }
    _ => None
  }
}

///|
/// [kind t]
fn[A] t2print_kind(t : GlbTypexpr[A]) -> GlbTypexpr[A] raise {
  match t {
    GTypVar(id) => GTypVar(id)
    GTypRef(Other(kn), tl) =>
      match t2print_unfold(kn, tl) {
        None => t
        Some(t) => t2print_kind(t)
      }
    GTypArrow(_, _) | GTypRef(Tuple(_), _) => t
  }
}

///|
/// [val_printer]: the type arguments are given with erased variables (see
/// the header of tac2print.mbt).
pub(all) struct ValPrinter {
  val_printer : (
    @kernel.Env,
    @engine.EvarMap,
    Valexpr,
    @list.List[GlbTypexpr[Unit]],
  ) -> @lib.Pp raise
}

///|
/// [printers]
let t2print_printers : Ref[@sorted_map.SortedMap[@kernel.KerName, ValPrinter]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// [register_val_printer kn pr]
pub fn register_val_printer(kn : @kernel.KerName, pr : ValPrinter) -> Unit {
  t2print_printers.val = t2print_printers.val.insert(kn, pr)
}

///|
/// Erases the type variables of a type argument of a [ValPrinter].
fn[A] t2print_erase_type(t : GlbTypexpr[A]) -> GlbTypexpr[Unit] {
  match t {
    GTypVar(_) => GTypVar(())
    GTypArrow(t1, t2) =>
      GTypArrow(t2print_erase_type(t1), t2print_erase_type(t2))
    GTypRef(kn, tl) => GTypRef(kn, tl.map(t2print_erase_type))
  }
}

///|
/// [pr_valexpr_gen env sigma lvl v t]
fn[A] t2print_pr_valexpr_gen(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lvl : ExpLevel,
  v : Valexpr,
  t : GlbTypexpr[A],
) -> @lib.Pp raise {
  match t2print_kind(t) {
    GTypVar(_) => @lib.str("<poly>")
    GTypRef(Other(kn), params) => {
      let pr = t2print_printers.val.get(kn)
      match pr {
        Some(pr) =>
          // for now assume all printers produce atomic expressions so no
          // need to pass [lvl]
          (pr.val_printer)(env, sigma, v, params.map(t2print_erase_type))
        None => {
          let (_, repr) = interp_type(kn)
          if kn == t2print_t_list {
            let hd = match params {
              More(hd, ..) => hd
              Empty => raise Failure("hd")
            }
            t2print_pr_val_list(
              env,
              sigma,
              to_list(v => repr_to(valexpr, v), v),
              hd,
            )
          } else {
            match repr {
              GTydDef(None) => @lib.str("<abstr>")
              GTydDef(Some(_)) =>
                // Shouldn't happen thanks to kind
                abort("Tac2print.pr_valexpr_gen: assertion failed")
              GTydAlg(alg) =>
                if v.is_int() {
                  pr_internal_constructor(kn, to_int(v), true)
                } else {
                  let paren = match lvl {
                    E0 => t2print_paren
                    E1 | E2 | E3 | E4 | E5 => t2print_noparen
                  }
                  let (n, args) = to_block(v)
                  let (_, id, tpe) = t2print_find_constructor(
                    n,
                    false,
                    alg.galg_constructors,
                  )
                  let knc = t2print_change_kn_label(kn, id)
                  let args = t2print_pr_constrargs(env, sigma, params, args, tpe)
                  paren(pr_constructor(knc) + @lib.spc() + args)
                }
              GTydRec(rcd) => {
                let (_, args) = to_block(v)
                t2print_pr_record(env, sigma, params, args, rcd)
              }
              GTydOpn =>
                match to_open(v) {
                  (knc, []) => pr_constructor(knc)
                  (knc, args) => {
                    let paren = match lvl {
                      E0 => t2print_paren
                      E1 | E2 | E3 | E4 | E5 => t2print_noparen
                    }
                    let data = interp_constructor(knc)
                    let args = t2print_pr_constrargs(
                      env,
                      sigma,
                      params,
                      args,
                      data.cdata_args,
                    )
                    paren(pr_constructor(knc) + @lib.spc() + args)
                  }
                }
            }
          }
        }
      }
    }
    GTypArrow(_, _) => @lib.str("<fun>")
    GTypRef(Tuple(0), Empty) => @lib.str("()")
    GTypRef(Tuple(_), tl) => {
      let blk = @list.List(to_block(v).1[:])
      if blk.length() == tl.length() {
        let prs = []
        for p in blk.zip(tl) {
          prs.push(t2print_pr_valexpr_gen(env, sigma, E1, p.0, p.1))
        }
        @lib.hv(
          2,
          @lib.str("(") +
          @lib.prlist_with_sep(
            @lib.pr_comma,
            p => p,
            @list.List(prs[:]),
          ) +
          @lib.str(")"),
        )
      } else {
        @lib.str("<unknown>")
      }
    }
  }
}

///|
/// [pr_constrargs env sigma params args tpe]
fn[A] t2print_pr_constrargs(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  params : @list.List[GlbTypexpr[A]],
  args : Array[Valexpr],
  tpe : @list.List[GlbTypexpr[Int]],
) -> @lib.Pp raise {
  let subst = params.to_array()
  let tpe = tpe.map(t => t2print_subst_type(subst, t))
  let args = @list.List(args[:])
  let args = t2print_list_combine(args, tpe)
  t2print_pr_sequence(
    (p : (Valexpr, GlbTypexpr[A])) => t2print_pr_valexpr_gen(
      env,
      sigma,
      E0,
      p.0,
      p.1,
    ),
    args,
  )
}

///|
/// [pr_record env sigma params args rcd]
fn[A] t2print_pr_record(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  params : @list.List[GlbTypexpr[A]],
  args : Array[Valexpr],
  rcd : @list.List[(String, Bool, GlbTypexpr[Int])],
) -> @lib.Pp raise {
  let subst = params.to_array()
  let rcd = rcd.map(f => {
    let (id, _, tpe) = f
    (id, t2print_subst_type(subst, tpe))
  })
  let args = @list.List(args[:])
  let fields = t2print_list_combine(rcd, args)
  let pr_field = (f : ((String, GlbTypexpr[A]), Valexpr)) => {
    let ((id, t), arg) = f
    let pparg = t2print_pr_valexpr_gen(env, sigma, E1, arg, t)
    @lib.str(id) + @lib.spc() + @lib.str(":=") + @lib.spc() + pparg
  }
  @lib.str("{") +
  @lib.spc() +
  t2print_prlist_with_sep(@lib.pr_semicolon, pr_field, fields) +
  @lib.spc() +
  @lib.str("}")
}

///|
/// [pr_val_list env sigma args tpe]
fn[A] t2print_pr_val_list(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  args : @list.List[Valexpr],
  tpe : GlbTypexpr[A],
) -> @lib.Pp raise {
  let pr = v => t2print_pr_valexpr_gen(env, sigma, E4, v, tpe)
  @lib.hov(
    1,
    @lib.str("[") +
    t2print_prlist_with_sep(@lib.pr_semicolon, pr, args) +
    @lib.str("]"),
  )
}

///|
/// [pr_valexpr env sigma v t]
pub fn[A] pr_valexpr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v : Valexpr,
  t : GlbTypexpr[A],
) -> @lib.Pp raise {
  t2print_pr_valexpr_gen(env, sigma, E5, v, t)
}

///|
/// [register_init n f]
fn t2print_register_init(
  n : String,
  f : (@kernel.Env, @engine.EvarMap, Valexpr) -> @lib.Pp raise,
) -> Unit {
  let kn = @kernel.KerName::make(rocq_prefix, n)
  register_val_printer(kn, { val_printer: (env, sigma, v, _) => f(env, sigma, v) })
}

///|
/// The value printers registered at module level ([let () = register_init
/// "int" ...] to [let () = ... "Ltac2.Module" ... register_val_printer kn
/// { val_printer }]).
fn init_tac2print_1() -> Unit {
  t2print_register_init("int", (_, _, n) => {
    let n = to_int(n)
    @lib.int(n)
  })
  t2print_register_init("string", (_, _, s) => {
    let s = to_string(s)
    @lib.quote(@lib.str(s))
  })
  t2print_register_init("ident", (_, _, id) => {
    let id = to_ident(id)
    @lib.str("@") + @lib.str(id)
  })
  t2print_register_init("constr", (env, sigma, c) => {
    let c = to_constr(c)
    let c = @printing.pr_leconstr_env(env, sigma, c) catch {
      _ => @lib.str("...")
    }
    @lib.hov(2, @lib.str("constr:(") + c + @lib.str(")"))
  })
  t2print_register_init("preterm", (env, sigma, c) => {
    let c = to_preterm(c)
    // XXX should we get the ltac2 env out of the closure and print it too?
    // Maybe with a debug flag?
    let c = @printing.pr_closed_lglob_env(env, sigma, c) catch {
      _ => @lib.str("...")
    }
    @lib.hov(2, @lib.str("preterm:(") + c + @lib.str(")"))
  })
  t2print_register_init("pattern", (env, sigma, c) => {
    let c = to_pattern(c)
    let c = @printing.pr_lconstr_pattern_env(env, sigma, c) catch {
      _ => @lib.str("...")
    }
    @lib.hov(2, @lib.str("pat:(") + c + @lib.str(")"))
  })
  t2print_register_init("message", (_, _, pp) => {
    @lib.hov(2, @lib.str("message:(") + to_pp(pp) + @lib.str(")"))
  })
  t2print_register_init("err", (_, _, e) => {
    let e = to_err(e)
    @lib.hov(
      2,
      @lib.str("err:(") + @lib.CErrors::print_no_report(e.0) + @lib.str(")"),
    )
  })
  {
    let kn = @kernel.KerName::make(rocq_prefix, "array")
    let val_printer = (
      env : @kernel.Env,
      sigma : @engine.EvarMap,
      v : Valexpr,
      arg : @list.List[GlbTypexpr[Unit]],
    ) => {
      match arg {
        More(arg, tail=Empty) => {
          let (_, v) = to_block(v)
          @lib.str("[|") +
          @lib.spc() +
          t2print_prvect_with_sep(
            @lib.pr_semicolon,
            a => pr_valexpr(env, sigma, a, arg),
            v,
          ) +
          @lib.spc() +
          @lib.str("|]")
        }
        _ => abort("Tac2print: array printer: assertion failed")
      }
    }
    register_val_printer(kn, { val_printer, })
  }
  {
    let dp = @library.dirpath_of_string("Ltac2.Module") catch {
      _ => abort("Tac2print: invalid directory path")
    }
    let kn = @kernel.KerName::make(MPfile(dp), "t")
    let val_printer : (
      @kernel.Env,
      @engine.EvarMap,
      Valexpr,
      @list.List[GlbTypexpr[Unit]],
    ) -> @lib.Pp raise = (_env, _sigma, v, _arg) => {
      let v = to_modpath(v)
      // XXX nametab based printing? if so share with tac2core
      @lib.str("module:(") + v.print() + @lib.str(")")
    }
    register_val_printer(kn, { val_printer, })
  }
}

///|
/// [pr_profile_frame]
fn t2print_pr_profile_frame(f : Frame) -> @lib.Pp raise {
  match f {
    FrAnon(e) =>
      @lib.str("<fun ") +
      pr_glbexpr(avoid=@sorted_set.SortedSet::empty(), e) +
      @lib.str(">")
    FrLtac(kn) => pr_tacref(@sorted_set.SortedSet::empty(), kn)
    FrPrim(ml) =>
      @lib.str("<") +
      @lib.str(ml.mltac_plugin) +
      @lib.str(":") +
      @lib.str(ml.mltac_tactic) +
      @lib.str(">")
    FrExtn(tag) =>
      @lib.str("<extn:") + @lib.str(tag.tag_repr()) + @lib.str(">")
  }
}

///|
/// [let () = Hook.set Tac2bt.pr_frame_hook pr_profile_frame]
fn init_tac2print_2() -> Unit {
  pr_frame_hook_set(t2print_pr_profile_frame)
}
