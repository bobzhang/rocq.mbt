// Port of plugins/ltac2/tac2subst.ml: substitutions over the Ltac2 syntax
// trees (used by library objects and notations).
//
// Deviations:
// * OCaml's physical-equality sharing ([==], [List.Smart.map],
//   [Option.Smart.map]) is kept with [physical_equal] and the private
//   [t2subst_list_smart_map] / [t2subst_option_smart_map].
// * The substitution functions do not raise (as the [subst] functions of
//   library objects and [Gensubst]). The [ml_subst] of an ML object
//   ([GTacExt]) is a closure stored in a record, hence typed [raise]; the
//   substitution functions of ML objects are built from the non-raising
//   substitutions of the lower layers, so an error there is impossible and
//   aborts.
// * [assert false] (the [CTacSyn] / [CTacExt] cases of [subst_rawexpr])
//   aborts.
// * The two registrations of the module ([Gensubst.register_constr_subst],
//   [Gentactic.register_subst]) are [init_tac2subst_1] (init_order.mbt).

///|
/// [List.Smart.map]
fn[A] t2subst_list_smart_map(
  f : (A) -> A,
  l : @list.List[A],
) -> @list.List[A] {
  match l {
    Empty => l
    More(h, tail=tl) => {
      let h_ = f(h)
      let tl_ = t2subst_list_smart_map(f, tl)
      if physical_equal(h_, h) && physical_equal(tl_, tl) {
        l
      } else {
        tl_.prepend(h_)
      }
    }
  }
}

///|
/// [Option.Smart.map]
fn[A] t2subst_option_smart_map(f : (A) -> A, o : A?) -> A? {
  match o {
    None => o
    Some(x) => {
      let x_ = f(x)
      if physical_equal(x_, x) {
        o
      } else {
        Some(x_)
      }
    }
  }
}

///|
/// [subst_or_tuple f subst o]
fn[A] t2subst_subst_or_tuple(
  f : (@kernel.Substitution, A) -> A,
  subst : @kernel.Substitution,
  o : OrTuple[A],
) -> OrTuple[A] {
  match o {
    Tuple(_) => o
    Other(v) => {
      let v_ = f(subst, v)
      if physical_equal(v_, v) {
        o
      } else {
        Other(v_)
      }
    }
  }
}

///|
/// [subst_type subst t]
pub fn[A] subst_type(
  subst : @kernel.Substitution,
  t : GlbTypexpr[A],
) -> GlbTypexpr[A] {
  match t {
    GTypVar(_) => t
    GTypArrow(t1, t2) => {
      let t1_ = subst_type(subst, t1)
      let t2_ = subst_type(subst, t2)
      if physical_equal(t1_, t1) && physical_equal(t2_, t2) {
        t
      } else {
        GTypArrow(t1_, t2_)
      }
    }
    GTypRef(kn, tl) => {
      let kn_ = t2subst_subst_or_tuple(@kernel.subst_kn, subst, kn)
      let tl_ = t2subst_list_smart_map(t => subst_type(subst, t), tl)
      if physical_equal(kn_, kn) && physical_equal(tl_, tl) {
        t
      } else {
        GTypRef(kn_, tl_)
      }
    }
  }
}

///|
/// [subst_glb_pat subst pat]
fn t2subst_subst_glb_pat(subst : @kernel.Substitution, pat0 : GlbPat) -> GlbPat {
  match pat0 {
    GPatVar(_) | GPatAtm(_) => pat0
    GPatRef(ctor, pats) => {
      let ctor_ = {
        let ctyp_ = t2subst_option_smart_map(
          kn => @kernel.subst_kn(subst, kn),
          ctor.ctyp,
        )
        if physical_equal(ctyp_, ctor.ctyp) {
          ctor
        } else {
          { ..ctor, ctyp: ctyp_ }
        }
      }
      let pats_ = t2subst_list_smart_map(
        p => t2subst_subst_glb_pat(subst, p),
        pats,
      )
      if physical_equal(ctor_, ctor) && physical_equal(pats_, pats) {
        pat0
      } else {
        GPatRef(ctor_, pats_)
      }
    }
    GPatOr(pats) => {
      let pats_ = t2subst_list_smart_map(
        p => t2subst_subst_glb_pat(subst, p),
        pats,
      )
      if physical_equal(pats_, pats) {
        pat0
      } else {
        GPatOr(pats_)
      }
    }
    GPatAs(p, x) => {
      let p_ = t2subst_subst_glb_pat(subst, p)
      if physical_equal(p_, p) {
        pat0
      } else {
        GPatAs(p_, x)
      }
    }
  }
}

///|
/// [subst_expr subst e]
pub fn subst_expr(subst : @kernel.Substitution, e : GlbTacexpr) -> GlbTacexpr {
  match e {
    GTacAtm(_) | GTacVar(_) | GTacPrm(_) => e
    GTacRef(kn) => GTacRef(@kernel.subst_kn(subst, kn))
    GTacFun(ids, e) => GTacFun(ids, subst_expr(subst, e))
    GTacApp(f, args) => {
      // OCaml evaluates the arguments of the constructor right to left
      let args = args.map(e => subst_expr(subst, e))
      GTacApp(subst_expr(subst, f), args)
    }
    GTacLet(r, bs, e) => {
      let bs = bs.map(p => (p.0, subst_expr(subst, p.1)))
      GTacLet(r, bs, subst_expr(subst, e))
    }
    GTacCst(t, n, el) => {
      let t_ = t2subst_subst_or_tuple(@kernel.subst_kn, subst, t)
      let el_ = t2subst_list_smart_map(e => subst_expr(subst, e), el)
      if physical_equal(t_, t) && physical_equal(el_, el) {
        e
      } else {
        GTacCst(t_, n, el_)
      }
    }
    GTacCse(e, ci, cse0, cse1) => {
      let cse0_ = cse0.map(e => subst_expr(subst, e))
      let cse1_ = cse1.map(p => (p.0, subst_expr(subst, p.1)))
      let ci_ = t2subst_subst_or_tuple(@kernel.subst_kn, subst, ci)
      GTacCse(subst_expr(subst, e), ci_, cse0_, cse1_)
    }
    GTacWth(
      { opn_match: e0, opn_branch: br, opn_default: (na, def) }
    ) => {
      let e_ = subst_expr(subst, e0)
      let def_ = subst_expr(subst, def)
      let fold = (
        accu : @sorted_map.SortedMap[
          @kernel.KerName,
          (@kernel.Name, Array[@kernel.Name], GlbTacexpr),
        ],
        kn : @kernel.KerName,
        b : (@kernel.Name, Array[@kernel.Name], GlbTacexpr),
      ) => {
        let (self, vars, p) = b
        let kn_ = @kernel.subst_kn(subst, kn)
        let p_ = subst_expr(subst, p)
        if physical_equal(kn_, kn) && physical_equal(p_, p) {
          accu
        } else {
          accu.remove(kn).insert(kn_, (self, vars, p_))
        }
      }
      let br_ = br.fold(init=br, fold)
      if physical_equal(e_, e0) &&
        physical_equal(br_, br) &&
        physical_equal(def_, def) {
        e
      } else {
        GTacWth({ opn_match: e_, opn_default: (na, def_), opn_branch: br_ })
      }
    }
    GTacFullMatch(e0, brs) => {
      let e_ = subst_expr(subst, e0)
      let brs_ = t2subst_list_smart_map(
        pbr => {
          let (pat, br) = pbr
          let pat_ = t2subst_subst_glb_pat(subst, pat)
          let br_ = subst_expr(subst, br)
          if physical_equal(pat_, pat) && physical_equal(br_, br) {
            pbr
          } else {
            (pat_, br_)
          }
        },
        brs,
      )
      if physical_equal(e_, e0) && physical_equal(brs_, brs) {
        e
      } else {
        GTacFullMatch(e_, brs_)
      }
    }
    GTacPrj(kn, e0, p) => {
      let kn_ = @kernel.subst_kn(subst, kn)
      let e_ = subst_expr(subst, e0)
      if physical_equal(kn_, kn) && physical_equal(e_, e0) {
        e
      } else {
        GTacPrj(kn_, e_, p)
      }
    }
    GTacSet(kn, e0, p, r) => {
      let kn_ = @kernel.subst_kn(subst, kn)
      let e_ = subst_expr(subst, e0)
      let r_ = subst_expr(subst, r)
      if physical_equal(kn_, kn) &&
        physical_equal(e_, e0) &&
        physical_equal(r_, r) {
        e
      } else {
        GTacSet(kn_, e_, p, r_)
      }
    }
    GTacExt(arg) => {
      let tpe = interp_ml_object_id(arg.tag_id(), arg.tag_repr())
      let arg_ = (tpe.ml_subst)(subst, arg) catch {
        err =>
          abort(
            "Tac2subst.subst_expr: substitution of " +
            arg.tag_repr() +
            " raised " +
            err.to_string(),
          )
      }
      if physical_equal(arg_, arg) {
        e
      } else {
        GTacExt(arg_)
      }
    }
    GTacOpn(kn, el) => {
      let kn_ = @kernel.subst_kn(subst, kn)
      let el_ = t2subst_list_smart_map(e => subst_expr(subst, e), el)
      if physical_equal(kn_, kn) && physical_equal(el_, el) {
        e
      } else {
        GTacOpn(kn_, el_)
      }
    }
  }
}

///|
/// [subst_typedef subst e]
fn t2subst_subst_typedef(
  subst : @kernel.Substitution,
  e : GlbTypedef,
) -> GlbTypedef {
  match e {
    GTydDef(t) => {
      let t_ = t2subst_option_smart_map(t => subst_type(subst, t), t)
      if physical_equal(t_, t) {
        e
      } else {
        GTydDef(t_)
      }
    }
    GTydAlg(galg) => {
      let map = (p : (@lib.UserWarn?, String, @list.List[GlbTypexpr[Int]])) => {
        let (warn, c, tl) = p
        let tl_ = t2subst_list_smart_map(t => subst_type(subst, t), tl)
        if physical_equal(tl_, tl) {
          p
        } else {
          (warn, c, tl_)
        }
      }
      let constrs_ = t2subst_list_smart_map(map, galg.galg_constructors)
      if physical_equal(constrs_, galg.galg_constructors) {
        e
      } else {
        GTydAlg({ ..galg, galg_constructors: constrs_ })
      }
    }
    GTydRec(fields) => {
      let map = (p : (String, Bool, GlbTypexpr[Int])) => {
        let (c, mut_, t) = p
        let t_ = subst_type(subst, t)
        if physical_equal(t_, t) {
          p
        } else {
          (c, mut_, t_)
        }
      }
      let fields_ = t2subst_list_smart_map(map, fields)
      if physical_equal(fields_, fields) {
        e
      } else {
        GTydRec(fields_)
      }
    }
    GTydOpn => GTydOpn
  }
}

///|
/// [subst_quant_typedef subst qdef]
pub fn subst_quant_typedef(
  subst : @kernel.Substitution,
  qdef : GlbQuantTypedef,
) -> GlbQuantTypedef {
  let (prm, def) = qdef
  let def_ = t2subst_subst_typedef(subst, def)
  if physical_equal(def_, def) {
    qdef
  } else {
    (prm, def_)
  }
}

///|
/// [subst_type_scheme subst sch]
pub fn subst_type_scheme(
  subst : @kernel.Substitution,
  sch : TypeScheme,
) -> TypeScheme {
  let (prm, t) = sch
  let t_ = subst_type(subst, t)
  if physical_equal(t_, t) {
    sch
  } else {
    (prm, t_)
  }
}

///|
/// [subst_or_relid subst ref]
fn t2subst_subst_or_relid(
  subst : @kernel.Substitution,
  ref_ : OrRelid[OrTuple[@kernel.KerName]],
) -> OrRelid[OrTuple[@kernel.KerName]] {
  match ref_ {
    RelId(_) => ref_
    AbsKn(kn) => {
      let kn_ = t2subst_subst_or_tuple(@kernel.subst_kn, subst, kn)
      if physical_equal(kn_, kn) {
        ref_
      } else {
        AbsKn(kn_)
      }
    }
  }
}

///|
/// [subst_rawtype subst t]
fn t2subst_subst_rawtype(
  subst : @kernel.Substitution,
  t : RawTypexpr,
) -> RawTypexpr {
  let loc = t.loc
  match t.v {
    CTypVar(_) => t
    CTypArrow(t1, t2) => {
      let t1_ = t2subst_subst_rawtype(subst, t1)
      let t2_ = t2subst_subst_rawtype(subst, t2)
      if physical_equal(t1_, t1) && physical_equal(t2_, t2) {
        t
      } else {
        @lib.CAst::make(CTypArrow(t1_, t2_), loc?)
      }
    }
    CTypRef(ref_, tl) => {
      let ref__ = t2subst_subst_or_relid(subst, ref_)
      let tl_ = t2subst_list_smart_map(t => t2subst_subst_rawtype(subst, t), tl)
      if physical_equal(ref__, ref_) && physical_equal(tl_, tl) {
        t
      } else {
        @lib.CAst::make(CTypRef(ref__, tl_), loc?)
      }
    }
  }
}

///|
/// [subst_tacref subst ref]
fn t2subst_subst_tacref(
  subst : @kernel.Substitution,
  ref_ : OrRelid[Tacref],
) -> OrRelid[Tacref] {
  match ref_ {
    RelId(_) => ref_
    AbsKn(TacConstant(kn)) => {
      let kn_ = @kernel.subst_kn(subst, kn)
      if physical_equal(kn_, kn) {
        ref_
      } else {
        AbsKn(TacConstant(kn_))
      }
    }
    AbsKn(TacAbbrev(kn)) => {
      let kn_ = @kernel.subst_kn(subst, kn)
      if physical_equal(kn_, kn) {
        ref_
      } else {
        AbsKn(TacAbbrev(kn_))
      }
    }
  }
}

///|
/// [subst_projection subst prj]
fn t2subst_subst_projection(
  subst : @kernel.Substitution,
  prj : OrRelid[@kernel.KerName],
) -> OrRelid[@kernel.KerName] {
  match prj {
    RelId(_) => prj
    AbsKn(kn) => {
      let kn_ = @kernel.subst_kn(subst, kn)
      if physical_equal(kn_, kn) {
        prj
      } else {
        AbsKn(kn_)
      }
    }
  }
}

///|
/// [subst_rawpattern subst p]
fn t2subst_subst_rawpattern(
  subst : @kernel.Substitution,
  p : RawPatexpr,
) -> RawPatexpr {
  let loc = p.loc
  match p.v {
    CPatVar(_) | CPatAtm(_) => p
    CPatRef(c, pl) => {
      let pl_ = t2subst_list_smart_map(
        p => t2subst_subst_rawpattern(subst, p),
        pl,
      )
      let c_ = t2subst_subst_or_relid(subst, c)
      if physical_equal(pl_, pl) && physical_equal(c_, c) {
        p
      } else {
        @lib.CAst::make(CPatRef(c_, pl_), loc?)
      }
    }
    CPatCnv(pat, ty) => {
      let pat_ = t2subst_subst_rawpattern(subst, pat)
      let ty_ = t2subst_subst_rawtype(subst, ty)
      if physical_equal(pat_, pat) && physical_equal(ty_, ty) {
        p
      } else {
        @lib.CAst::make(CPatCnv(pat_, ty_), loc?)
      }
    }
    CPatOr(pl) => {
      let pl_ = t2subst_list_smart_map(
        p => t2subst_subst_rawpattern(subst, p),
        pl,
      )
      if physical_equal(pl_, pl) {
        p
      } else {
        @lib.CAst::make(CPatOr(pl_), loc?)
      }
    }
    CPatAs(pat, x) => {
      let pat_ = t2subst_subst_rawpattern(subst, pat)
      if physical_equal(pat_, pat) {
        p
      } else {
        @lib.CAst::make(CPatAs(pat_, x), loc?)
      }
    }
    CPatRecord(el) => {
      let map = (q : (OrRelid[@kernel.KerName], RawPatexpr)) => {
        let (prj, e) = q
        let prj_ = t2subst_subst_projection(subst, prj)
        let e_ = t2subst_subst_rawpattern(subst, e)
        if physical_equal(prj_, prj) && physical_equal(e_, e) {
          q
        } else {
          (prj_, e_)
        }
      }
      let el_ = t2subst_list_smart_map(map, el)
      if physical_equal(el_, el) {
        p
      } else {
        @lib.CAst::make(CPatRecord(el_), loc?)
      }
    }
  }
}

///|
/// [subst_rawexpr subst t] (used for notations)
pub fn subst_rawexpr(subst : @kernel.Substitution, t : RawTacexpr) -> RawTacexpr {
  let loc = t.loc
  match t.v {
    CTacAtm(_) => t
    CTacRef(ref_) => {
      let ref__ = t2subst_subst_tacref(subst, ref_)
      if physical_equal(ref__, ref_) {
        t
      } else {
        @lib.CAst::make(CTacRef(ref__), loc?)
      }
    }
    CTacCst(ref_) => {
      let ref__ = t2subst_subst_or_relid(subst, ref_)
      if physical_equal(ref__, ref_) {
        t
      } else {
        @lib.CAst::make(CTacCst(ref__), loc?)
      }
    }
    CTacFun(bnd, e) => {
      let map = pat => t2subst_subst_rawpattern(subst, pat)
      let bnd_ = t2subst_list_smart_map(map, bnd)
      let e_ = subst_rawexpr(subst, e)
      if physical_equal(bnd_, bnd) && physical_equal(e_, e) {
        t
      } else {
        @lib.CAst::make(CTacFun(bnd_, e_), loc?)
      }
    }
    CTacApp(e, el) => {
      let e_ = subst_rawexpr(subst, e)
      let el_ = t2subst_list_smart_map(e => subst_rawexpr(subst, e), el)
      if physical_equal(e_, e) && physical_equal(el_, el) {
        t
      } else {
        @lib.CAst::make(CTacApp(e_, el_), loc?)
      }
    }
    CTacLet(isrec, bnd, e) => {
      let map = (p : (RawPatexpr, RawTacexpr)) => {
        let (na, e) = p
        let na_ = t2subst_subst_rawpattern(subst, na)
        let e_ = subst_rawexpr(subst, e)
        if physical_equal(na_, na) && physical_equal(e_, e) {
          p
        } else {
          (na_, e_)
        }
      }
      let bnd_ = t2subst_list_smart_map(map, bnd)
      let e_ = subst_rawexpr(subst, e)
      if physical_equal(bnd_, bnd) && physical_equal(e_, e) {
        t
      } else {
        @lib.CAst::make(CTacLet(isrec, bnd_, e_), loc?)
      }
    }
    CTacCnv(e, c) => {
      let e_ = subst_rawexpr(subst, e)
      let c_ = t2subst_subst_rawtype(subst, c)
      if physical_equal(c_, c) && physical_equal(e_, e) {
        t
      } else {
        @lib.CAst::make(CTacCnv(e_, c_), loc?)
      }
    }
    CTacSeq(e1, e2) => {
      let e1_ = subst_rawexpr(subst, e1)
      let e2_ = subst_rawexpr(subst, e2)
      if physical_equal(e1_, e1) && physical_equal(e2_, e2) {
        t
      } else {
        @lib.CAst::make(CTacSeq(e1_, e2_), loc?)
      }
    }
    CTacIft(e, e1, e2) => {
      let e_ = subst_rawexpr(subst, e)
      let e1_ = subst_rawexpr(subst, e1)
      let e2_ = subst_rawexpr(subst, e2)
      if physical_equal(e_, e) &&
        physical_equal(e1_, e1) &&
        physical_equal(e2_, e2) {
        t
      } else {
        @lib.CAst::make(CTacIft(e_, e1_, e2_), loc?)
      }
    }
    CTacCse(e, bl) => {
      let map = (x : (RawPatexpr, RawTacexpr)) => {
        let (p, e) = x
        let p_ = t2subst_subst_rawpattern(subst, p)
        let e_ = subst_rawexpr(subst, e)
        if physical_equal(p_, p) && physical_equal(e_, e) {
          x
        } else {
          (p_, e_)
        }
      }
      let e_ = subst_rawexpr(subst, e)
      let bl_ = t2subst_list_smart_map(map, bl)
      if physical_equal(e_, e) && physical_equal(bl_, bl) {
        t
      } else {
        @lib.CAst::make(CTacCse(e_, bl_), loc?)
      }
    }
    CTacRec(def, el) => {
      let def_ = t2subst_option_smart_map(e => subst_rawexpr(subst, e), def)
      let map = (p : (OrRelid[@kernel.KerName], RawTacexpr)) => {
        let (prj, e) = p
        let prj_ = t2subst_subst_projection(subst, prj)
        let e_ = subst_rawexpr(subst, e)
        if physical_equal(prj_, prj) && physical_equal(e_, e) {
          p
        } else {
          (prj_, e_)
        }
      }
      let el_ = t2subst_list_smart_map(map, el)
      if physical_equal(def_, def) && physical_equal(el_, el) {
        t
      } else {
        @lib.CAst::make(CTacRec(def_, el_), loc?)
      }
    }
    CTacPrj(e, prj) => {
      let prj_ = t2subst_subst_projection(subst, prj)
      let e_ = subst_rawexpr(subst, e)
      if physical_equal(prj_, prj) && physical_equal(e_, e) {
        t
      } else {
        @lib.CAst::make(CTacPrj(e_, prj_), loc?)
      }
    }
    CTacSet(e, prj, r) => {
      let prj_ = t2subst_subst_projection(subst, prj)
      let e_ = subst_rawexpr(subst, e)
      let r_ = subst_rawexpr(subst, r)
      if physical_equal(prj_, prj) &&
        physical_equal(e_, e) &&
        physical_equal(r_, r) {
        t
      } else {
        @lib.CAst::make(CTacSet(e_, prj_, r_), loc?)
      }
    }
    CTacGlb(prms, args, body, ty) => {
      let args_ = t2subst_list_smart_map(
        o => {
          let (na, arg, ty) = o
          let arg_ = subst_rawexpr(subst, arg)
          let ty_ = t2subst_option_smart_map(t => subst_type(subst, t), ty)
          if physical_equal(arg_, arg) && physical_equal(ty_, ty) {
            o
          } else {
            (na, arg_, ty_)
          }
        },
        args,
      )
      let body_ = subst_expr(subst, body)
      let ty_ = subst_type(subst, ty)
      if physical_equal(args_, args) &&
        physical_equal(body_, body) &&
        physical_equal(ty_, ty) {
        t
      } else {
        @lib.CAst::make(CTacGlb(prms, args_, body_, ty_), loc?)
      }
    }
    // Should not be generated by globalization
    CTacSyn(_) | CTacExt(_) =>
      abort("Tac2subst.subst_rawexpr: assertion failed")
  }
}

///|
/// [let () = Gensubst.register_constr_subst Tac2env.wit_ltac2_constr ...]
/// and [let () = Gentactic.register_subst Tac2env.wit_ltac2_tac subst_expr].
fn init_tac2subst_1() -> Unit {
  @pretyping.Gensubst::register_constr_subst(wit_ltac2_constr, (s, p) => {
    let (ids, e) = p
    (ids, subst_expr(s, e))
  })
  @tactics.Gentactic::register_subst(wit_ltac2_tac, subst_expr)
}
