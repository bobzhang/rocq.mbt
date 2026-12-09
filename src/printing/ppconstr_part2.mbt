// Port of printing/ppconstr.ml (second part: (co)fixpoints, cases, the
// modular term printer, its fixpoint, [term_pr] and [CompactedDecl]).
// See ppconstr.mbt for the deviations.
//
// Further deviations:
// * The modular printer [modular_constr_pr ~flags pr sep lev_after
//   inherited a] takes the recursive printer as a [PrFun]; its fixpoint is
//   [pr_sep] (OCaml's first [pr]), [pr_nosep] the version with an empty
//   separator and [pr_hack] the version with the toplevel [@f] hack.
// * [term_pr] is a record of raising closures; [set_term_pr] replaces it.
// * [Id.t EConstr.binder_annot] (the name and relevance of a named
//   declaration) is the pair [(String, @kernel.Relevance)].

///|
/// The recursive term printer given to [modular_constr_pr]:
/// [pr sep lev_after inherited a].
pub type PrFun = (
  () -> @lib.Pp,
  Int?,
  @interp.EntryRelativeLevel,
  @interp.ConstrExpr,
) -> @lib.Pp raise

///|
fn pr_recursive_decl(
  flags~ : PpFlags,
  pr : PrConstr,
  pr_dangling : PrConstr,
  lev_after : Int?,
  kw : String,
  dangling_with_for : Bool,
  id : String,
  bl : @list.List[@interp.LocalBinderExpr],
  annot : @lib.Pp,
  t : @interp.ConstrExpr,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise {
  let pr_body = if dangling_with_for { pr_dangling } else { pr }
  let pbody = pr_sep_com(() => @lib.brk(1, 2), c => pr_body(lev_after, ltop, c), c)
  let ptype = pr_opt_type_spc(pr, t)
  let pbl = pr_undelimited_binders(flags~, () => @lib.spc(), true, pr, bl)
  @lib.hov(
    0,
    @lib.str(kw) +
    @lib.brk(1, 2) +
    pr_id(id) +
    (if bl.is_empty() {
      @lib.mt()
    } else {
      @lib.brk(1, 2)
    }) +
    @lib.hov(0, pbl + annot) +
    ptype +
    @lib.str(" :="),
  ) +
  pbody
}

///|
/// [pr_guard_annot pr_aux bl ro]
pub fn pr_guard_annot(
  pr_aux : (@interp.ConstrExpr) -> @lib.Pp raise?,
  bl : @list.List[@interp.LocalBinderExpr],
  ro : @interp.FixpointOrderExpr?,
) -> @lib.Pp raise? {
  match ro {
    None => @lib.mt()
    Some({ v: ro, .. }) =>
      match ro {
        CStructRec({ v: id, .. }) => {
          let ids = []
          for b in bl {
            match b {
              CLocalAssum(nal, _, _, _) => for na in nal { ids.push(na) }
              CLocalDef(_, _, _, _) => ()
              CLocalPattern(_) =>
                abort("Assert_failure: Ppconstr.pr_guard_annot")
            }
          }
          if ids.length() > 1 {
            @lib.spc() +
            @lib.str("{") +
            keyword("struct") +
            @lib.brk(1, 1) +
            pr_id(id) +
            @lib.str("}")
          } else {
            @lib.mt()
          }
        }
        CWfRec(id, c) => {
          let pid = pr_lident(id)
          let pc = pr_aux(c)
          @lib.spc() +
          @lib.str("{") +
          keyword("wf") +
          @lib.brk(1, 1) +
          pc +
          @lib.brk(1, 1) +
          pid +
          @lib.str("}")
        }
        CMeasureRec(id, m, r) => {
          // As in OCaml, the closing brace is printed only with a name
          let rest = match id {
            None => @lib.mt()
            Some(id) => {
              let pr_ = match r {
                None => @lib.mt()
                Some(r) => @lib.str(" on ") + pr_aux(r)
              }
              let pid = pr_lident(id)
              @lib.brk(1, 1) + pid + pr_ + @lib.str("}")
            }
          }
          let pm = pr_aux(m)
          @lib.spc() +
          @lib.str("{") +
          keyword("measure") +
          @lib.brk(1, 1) +
          pm +
          rest
        }
      }
  }
}

///|
fn pr_fixdecl(
  flags~ : PpFlags,
  pr : PrConstr,
  prd : PrConstr,
  lev_after : Int?,
  kw : String,
  dangling_with_for : Bool,
  d : @interp.FixExpr,
) -> @lib.Pp raise {
  let ({ v: id, .. }, _, ro, bl, t, c) = d
  let annot = pr_guard_annot(c => pr(no_after, lsimpleconstr, c), bl, ro)
  pr_recursive_decl(
    flags~,
    pr,
    prd,
    lev_after,
    kw,
    dangling_with_for,
    id,
    bl,
    annot,
    t,
    c,
  )
}

///|
fn pr_cofixdecl(
  flags~ : PpFlags,
  pr : PrConstr,
  prd : PrConstr,
  lev_after : Int?,
  kw : String,
  dangling_with_for : Bool,
  d : @interp.CofixExpr,
) -> @lib.Pp raise {
  let ({ v: id, .. }, _, bl, t, c) = d
  pr_recursive_decl(
    flags~,
    pr,
    prd,
    lev_after,
    kw,
    dangling_with_for,
    id,
    bl,
    @lib.mt(),
    t,
    c,
  )
}

///|
fn[D] pr_recursive(
  lev_after : Int?,
  kw : String,
  pr_decl : (Int?, String, Bool, D) -> @lib.Pp raise,
  id : String,
  l : @list.List[D],
) -> @lib.Pp raise {
  match l {
    Empty =>
      @lib.CErrors::anomaly(@lib.str("(co)fixpoint with no definition."))
    More(d1, tail=Empty) => pr_decl(lev_after, kw, false, d1)
    More(d1, tail=dl) => {
      let pdl = prlist_with_sep_r(
        @lib.fnl,
        d => pr_decl(no_after, "with", true, d),
        dl,
      )
      let pd1 = pr_decl(no_after, kw, true, d1)
      pd1 +
      @lib.fnl() +
      pdl +
      @lib.fnl() +
      keyword("for") +
      @lib.spc() +
      pr_id(id)
    }
  }
}

///|
fn pr_as_in(
  flags~ : PpFlags,
  pr : PrConstr,
  na : @lib.CAst[@kernel.Name]?,
  indnalopt : @interp.CasesPatternExpr?,
) -> @lib.Pp raise {
  let pin = match indnalopt {
    None => @lib.mt()
    Some(t) =>
      @lib.spc() +
      keyword("in") +
      @lib.spc() +
      pr_patt(flags~, pr, no_after, ltop, t)
  }
  // Decision of printing "_" or not moved to constrextern.ml
  let pas = match na {
    Some(na) => @lib.spc() + keyword("as") + @lib.spc() + pr_lname(na)
    None => @lib.mt()
  }
  pas + pin
}

///|
fn pr_case_item(
  flags~ : PpFlags,
  pr : PrConstr,
  item : @interp.CaseExpr,
) -> @lib.Pp raise {
  let (tm, as_clause, in_clause) = item
  let pas = pr_as_in(flags~, pr, as_clause, in_clause)
  @lib.hov(0, pr(no_after, LevelLe(lcast), tm) + pas)
}

///|
fn pr_case_type(pr : PrConstr, po : @interp.ConstrExpr?) -> @lib.Pp raise {
  match po {
    None => @lib.mt()
    Some({ v: CHole(h), .. }) if is_anonymous_hole(h) => @lib.mt()
    Some(p) =>
      @lib.spc() +
      @lib.hov(
        2,
        keyword("return") +
        pr_sep_com(@lib.spc, c => pr(no_after, lcase_type, c), p),
      )
  }
}

///|
fn pr_simple_return_type(
  pr : PrConstr,
  na : @lib.CAst[@kernel.Name]?,
  po : @interp.ConstrExpr?,
) -> @lib.Pp raise {
  let pt = pr_case_type(pr, po)
  (match na {
    Some({ v: Name(id), .. }) =>
      @lib.spc() + keyword("as") + @lib.spc() + pr_id(id)
    _ => @lib.mt()
  }) +
  pt
}

///|
fn[F, L] pr_proj(
  pr : PrConstr,
  pr_app : (PrConstr, Int?, F, L) -> @lib.Pp raise,
  a : @interp.ConstrExpr,
  f : F,
  l : L,
) -> @lib.Pp raise {
  let papp = pr_app(pr, no_after, f, l)
  let pa = pr(Some(lproj), LevelLe(lproj), a)
  @lib.hov(0, pa + @lib.cut() + @lib.str(".(") + papp + @lib.str(")"))
}

///|
fn pr_appexpl(
  pr : PrConstr,
  lev_after : Int?,
  fus : (@library.Qualid, @interp.InstanceExpr?),
  l : @list.List[@interp.ConstrExpr],
) -> @lib.Pp raise {
  let (f, us) = fus
  let pargs = match l {
    Empty => @lib.mt()
    _ => {
      let (last, l) = sep_last(l)
      let plast = pr_sep_com(
        @lib.spc,
        c => pr(lev_after, LevelLt(lapp), c),
        last,
      )
      let pl = prlist_r(
        a => pr_sep_com(@lib.spc, c => pr(Some(lapp), LevelLt(lapp), c), a),
        l,
      )
      pl + plast
    }
  }
  @lib.hov(
    2,
    @lib.str("@") + pr_reference(f) + pr_universe_instance_expr(us) + pargs,
  )
}

///|
fn pr_app(
  pr : PrConstr,
  lev_after : Int?,
  a : @interp.ConstrExpr,
  l : @list.List[(@interp.ConstrExpr, @lib.CAst[@interp.Explicitation]?)],
) -> @lib.Pp raise {
  let pargs = match l {
    Empty => @lib.mt()
    _ => {
      let (last, l) = sep_last(l)
      let plast = pr_expl_args(pr, lev_after, last)
      let pl = prlist_r(
        a => {
          let pa = pr_expl_args(pr, Some(lapp), a)
          @lib.spc() + pa
        },
        l,
      )
      pl + @lib.spc() + plast
    }
  }
  @lib.hov(2, pr(Some(lapp), LevelLt(lapp), a) + pargs)
}

///|
fn pr_forall(n : Int) -> @lib.Pp {
  let c = pr_com_at(n)
  keyword("forall") + c + @lib.spc()
}

///|
fn pr_fun(n : Int) -> @lib.Pp {
  let c = pr_com_at(n)
  keyword("fun") + c + @lib.spc()
}

///|
fn pr_fun_sep() -> @lib.Pp {
  @lib.str(" =>")
}

///|
fn pr_dangling_with_for(
  sep : () -> @lib.Pp,
  pr : PrFun,
  lev_after : Int?,
  inherited : @interp.EntryRelativeLevel,
  a : @interp.ConstrExpr,
) -> @lib.Pp raise {
  match a.v {
    CFix(_, More(_, tail=Empty)) | CCoFix(_, More(_, tail=Empty)) =>
      pr(sep, lev_after, LevelLe(latom), a)
    _ => pr(sep, lev_after, inherited, a)
  }
}

///|
fn pr_cast(k : @kernel.CastKind?) -> @lib.Pp {
  match k {
    Some(DEFAULTcast) => @lib.str(":")
    Some(VMcast) => @lib.str("<:")
    Some(NATIVEcast) => @lib.str("<<:")
    None => @lib.str(":>")
  }
}

///|
priv enum RawOrGlobGenarg {
  Rawarg(@pretyping.GenConstrRaw)
  Globarg(@pretyping.GenConstrGlb)
}

///|
fn pr_genarg(arg : RawOrGlobGenarg) -> @lib.Pp raise {
  // In principle this may use the env/sigma, in practice not sure if it
  // does except through pr_constr_expr in beautify mode.
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (name, parg) = match arg {
    Globarg(arg) => (arg.tag().repr(), glb_print_constr(arg))
    Rawarg(arg) => (arg.tag().repr(), raw_print_constr(arg))
  }
  let parg = match parg {
    PrinterBasic(pp) => pp(env, sigma)
    PrinterNeedsLevel({ default_already_surrounded: level, printer, .. }) =>
      printer(env, sigma, level)
  }
  let name =
    // cheat the name system
    // there should be a better way to handle this
    if name == "ltac_in_term" {
      "ltac"
    } else if name == "ltac2:in-constr" {
      "ltac2"
    } else if name == "ltac2:quotation" {
      ""
    } else {
      name
    }
  if name.is_empty() {
    parg
  } else {
    @lib.hov(2, @lib.str(name) + @lib.str(":(") + parg + @lib.str(")"))
  }
}

///|
/// The argument of [pr_appexpl] in the [CAppExpl]/[CApp] cases of the
/// "[.. t ..]" special form, if [a] is one.
fn ldots_arg(a : @interp.ConstrExprR) -> @interp.ConstrExpr? {
  let is_ldots = (qid : @library.Qualid) => @library.qualid_is_ident(qid) &&
    @library.qualid_basename(qid) == @interp.ldots_var
  match a {
    CAppExpl((qid, _), More(t, tail=Empty)) if is_ldots(qid) => Some(t)
    CApp({ v: CRef(qid, _), .. }, More((t, None), tail=Empty)) if is_ldots(qid) =>
      Some(t)
    _ => None
  }
}

///|
/// Whether [fx] is a single (co)fixpoint named [x].
fn is_fix_named(fx : @interp.ConstrExpr, x : String) -> Bool {
  match fx.v {
    CFix({ v: x_, .. }, More(_, tail=Empty))
    | CCoFix({ v: x_, .. }, More(_, tail=Empty)) => x == x_
    _ => false
  }
}

///|
/// [modular_constr_pr ~flags pr sep lev_after inherited a]: prints the head
/// of [a] and calls [pr] on its subterms.
pub fn modular_constr_pr(
  flags~ : PpFlags,
  pr : PrFun,
  sep : () -> @lib.Pp,
  lev_after : Int?,
  inherited : @interp.EntryRelativeLevel,
  a : @interp.ConstrExpr,
) -> @lib.Pp raise {
  fn ret(cmds : (Int?) -> @lib.Pp raise, prec : Int) -> @lib.Pp raise {
    let no_surround = @interp.prec_less(prec, inherited)
    let lev_after = if no_surround { lev_after } else { no_after }
    let pp = cmds(lev_after) // [tag_constr_expr] does not tag
    let pp = if no_surround { pp } else { @lib.surround(pp) }
    let ps = sep()
    pr_with_comments_opt(a.loc, ps + pp)
  }

  let pr_mt : PrConstr = (lev_after, inherited, c) => pr(
    @lib.mt,
    lev_after,
    inherited,
    c,
  )
  let pr_dangling : PrConstr = (lev_after, inherited, c) => pr_dangling_with_for(
    @lib.mt,
    pr,
    lev_after,
    inherited,
    c,
  )
  match a.v {
    CRef(r, us) => ret(_ => pr_cref(r, us), latom)
    CFix(id, fix) =>
      ret(
        lev_after => @lib.hv(
          0,
          pr_recursive(
            lev_after,
            "fix",
            (lev_after, kw, dwf, d) => pr_fixdecl(
              flags~,
              pr_mt,
              pr_dangling,
              lev_after,
              kw,
              dwf,
              d,
            ),
            id.v,
            fix,
          ),
        ),
        lfix,
      )
    CCoFix(id, cofix) =>
      ret(
        lev_after => @lib.hv(
          0,
          pr_recursive(
            lev_after,
            "cofix",
            (lev_after, kw, dwf, d) => pr_cofixdecl(
              flags~,
              pr_mt,
              pr_dangling,
              lev_after,
              kw,
              dwf,
              d,
            ),
            id.v,
            cofix,
          ),
        ),
        lfix,
      )
    CProdN(bl, a) =>
      ret(
        lev_after => {
          let pa = pr(@lib.spc, lev_after, ltop, a)
          let pbl = pr_delimited_binders(
            flags~,
            pr_forall,
            () => @lib.spc(),
            true,
            pr_mt,
            bl,
          )
          @lib.hov(0, @lib.hov(2, pbl) + @lib.str(",") + pa)
        },
        lprod,
      )
    CLambdaN(bl, a) =>
      ret(
        lev_after => {
          let pa = pr(@lib.spc, lev_after, ltop, a)
          let pbl = pr_delimited_binders(
            flags~,
            pr_fun,
            () => @lib.spc(),
            true,
            pr_mt,
            bl,
          )
          @lib.hov(0, @lib.hov(2, pbl) + pr_fun_sep() + pa)
        },
        llambda,
      )
    CLetIn({ v: Name(x), .. }, fx, _, b) if is_fix_named(fx, x) =>
      ret(
        lev_after => {
          let pb = pr(@lib.spc, lev_after, ltop, b)
          let pfx = pr(@lib.mt, no_after, ltop, fx)
          @lib.hv(
            0,
            @lib.hov(
              2,
              keyword("let") + @lib.spc() + pfx + @lib.spc() + keyword("in"),
            ) +
            pb,
          )
        },
        lletin,
      )
    CLetIn(x, a, t, b) =>
      ret(
        lev_after => {
          let pb = pr(@lib.spc, lev_after, ltop, b)
          let pa = pr(@lib.spc, no_after, ltop, a)
          let pt = pr_opt_no_spc_r(
            t => @lib.str(" :") + @lib.ws(1) + pr(@lib.mt, no_after, ltop, t),
            t,
          )
          let px = pr_lname(x)
          @lib.hv(
            0,
            @lib.hov(
              2,
              keyword("let") +
              @lib.spc() +
              px +
              pt +
              @lib.str(" :=") +
              pa +
              @lib.spc() +
              keyword("in"),
            ) +
            pb,
          )
        },
        lletin,
      )
    CProj(true, (f, us), l, c) => {
      let l = l.map(x => match x {
        (c, None) => c
        _ => abort("Assert_failure: Ppconstr.pr")
      })
      ret(_ => pr_proj(pr_mt, pr_appexpl, c, (f, us), l), lproj)
    }
    CProj(false, (f, us), l, c) =>
      ret(
        _ => pr_proj(pr_mt, pr_app, c, @lib.CAst::make(CRef(f, us)), l),
        lproj,
      )
    av if ldots_arg(av) is Some(t) =>
      ret(
        _ => {
          let pt = pr(@lib.spc, no_after, LevelLe(latom), t)
          @lib.hov(0, @lib.str("..") + pt + @lib.spc() + @lib.str(".."))
        },
        larg,
      )
    CAppExpl((f, us), l) =>
      ret(lev_after => pr_appexpl(pr_mt, lev_after, (f, us), l), lapp)
    CApp(a, l) => ret(lev_after => pr_app(pr_mt, lev_after, a, l), lapp)
    CRecord(def, l) => {
      let def = match def {
        None => None
        Some(d) => Some(pr(@lib.mt, no_after, LevelLe(lproj), d))
      }
      ret(
        _ => pr_record_body(
          "{|",
          "|}",
          c => pr(@lib.spc, no_after, ltop, c),
          def,
          l,
        ),
        latom,
      )
    }
    CCases(
      LetPatternStyle,
      rtntypopt,
      More((c, as_clause, in_clause), tail=Empty),
      More({ v: (More(More(p, tail=Empty), tail=Empty), b), .. }, tail=Empty)
    ) =>
      ret(
        lev_after => {
          let pb = pr(@lib.spc, lev_after, ltop, b)
          let prt = pr_case_type(pr_dangling, rtntypopt)
          let pc = pr(@lib.spc, no_after, ltop, c)
          let pas = pr_as_in(flags~, pr_mt, as_clause, in_clause)
          let pp = pr_patt(flags~, pr_mt, no_after, ltop, p)
          @lib.hv(
            0,
            keyword("let") +
            @lib.spc() +
            @lib.str("'") +
            @lib.hov(
              0,
              pp +
              pas +
              @lib.str(" :=") +
              pc +
              prt +
              @lib.spc() +
              keyword("in") +
              pb,
            ),
          )
        },
        lletpattern,
      )
    CCases(
      IfStyle,
      _,
      More((c, as_clause, in_clause), tail=Empty),
      More(
        { v: (More(More(p, tail=Empty), tail=Empty), b1), .. },
        tail=More({ v: (_, b2), .. }, tail=Empty)
      )
    ) =>
      ret(
        lev_after => {
          let pb2 = pr(() => @lib.brk(1, 1), lev_after, ltop, b2)
          let pb1 = pr(() => @lib.brk(1, 1), no_after, ltop, b1)
          let pp = pr_patt(flags~, pr_mt, no_after, ltop, p)
          let pas = pr_as_in(flags~, pr_mt, as_clause, in_clause)
          let pc = pr(@lib.mt, no_after, ltop, c)
          @lib.hv(
            0,
            @lib.hov(
              1,
              keyword("if") +
              @lib.spc() +
              pc +
              pas +
              @lib.spc() +
              keyword("is") +
              @lib.spc() +
              pp,
            ) +
            @lib.spc() +
            @lib.hov(0, keyword("then") + pb1) +
            @lib.spc() +
            @lib.hov(0, keyword("else") + pb2),
          )
        },
        lif,
      )
    CCases(_, rtntypopt, c, eqns) =>
      ret(
        _ => {
          let peqns = prlist_r(e => pr_eqn(flags~, pr_mt, e), eqns)
          let prt = pr_case_type(pr_dangling, rtntypopt)
          let pc = prlist_with_sep_r(
            sep_v,
            x => pr_case_item(flags~, pr_dangling, x),
            c,
          )
          @lib.v(
            0,
            @lib.hv(
              0,
              keyword("match") +
              @lib.brk(1, 2) +
              @lib.hov(0, pc + prt) +
              @lib.spc() +
              keyword("with"),
            ) +
            peqns +
            @lib.spc() +
            keyword("end"),
          )
        },
        latom,
      )
    CLetTuple(nal, (na, po), c, b) =>
      ret(
        lev_after => {
          let pb = pr(@lib.spc, lev_after, ltop, b)
          let pc = pr(@lib.spc, no_after, ltop, c)
          let prt = pr_simple_return_type(pr_mt, na, po)
          let pnal = @lib.prlist_with_sep(sep_v, pr_lname, nal)
          @lib.hv(
            0,
            @lib.hov(
              2,
              keyword("let") +
              @lib.spc() +
              @lib.hov(
                1,
                @lib.str("(") + pnal + @lib.str(")") + prt + @lib.str(" :="),
              ) +
              pc +
              keyword(" in"),
            ) +
            pb,
          )
        },
        lletin,
      )
    CIf(c, (na, po), b1, b2) =>
      // On force les parenthèses autour d'un "if" sous-terme (même si le
      // parsing est lui plus tolérant)
      ret(
        lev_after => {
          let pb2 = pr(() => @lib.brk(1, 1), lev_after, ltop, b2)
          let pb1 = pr(() => @lib.brk(1, 1), no_after, ltop, b1)
          let prt = pr_simple_return_type(pr_mt, na, po)
          let pc = pr(@lib.mt, no_after, ltop, c)
          @lib.hv(
            0,
            @lib.hov(1, keyword("if") + @lib.spc() + pc + prt) +
            @lib.spc() +
            @lib.hov(0, keyword("then") + pb1) +
            @lib.spc() +
            @lib.hov(0, keyword("else") + pb2),
          )
        },
        lif,
      )
    CHole(Some(GNamedHole(false, id))) =>
      ret(_ => @lib.str("?[") + pr_id(id) + @lib.str("]"), latom)
    CHole(Some(GNamedHole(true, id))) =>
      ret(_ => @lib.str("?[?") + pr_id(id) + @lib.str("]"), latom)
    CHole(_) => ret(_ => @lib.str("_"), latom)
    CGenarg(arg) => {
      let pp = pr_genarg(Rawarg(arg))
      ret(_ => pp, latom)
    }
    CGenargGlob(arg) => {
      let pp = pr_genarg(Globarg(arg))
      ret(_ => pp, latom)
    }
    CEvar(n, l) => ret(_ => pr_evar_expr(pr_mt, n, l), latom)
    CPatVar(p) => ret(_ => @lib.str("@?") + pr_patvar(p), latom)
    CSort(s) => ret(_ => pr_sort_expr(s), latom)
    CCast(a, k, b) =>
      ret(
        lev_after => {
          let pb = pr(@lib.mt, lev_after, LevelLe(lprod), b)
          let pa = pr(@lib.mt, no_after, LevelLt(lcast), a)
          @lib.hv(0, pa + @lib.spc() + pr_cast(k) + @lib.ws(1) + pb)
        },
        lcast,
      )
    CNotation(
      _,
      { ntn_key: "( _ )", .. },
      More(NtnTypeArg(NtnTypeArgConstr(t)), tail=Empty)
    ) =>
      ret(
        _ => pr(() => @lib.str("("), no_after, ltop, t) + @lib.str(")"),
        latom,
      )
    CNotation(which, s, env) => {
      let l_not = find_notation_printing_rule(which, s).notation_printing_level
      let l_not = if overlap_right_left(which, s, lev_after) {
        max_int
      } else {
        l_not
      }
      ret(
        lev_after => pr_notation(
          flags~,
          lev_after,
          pr_mt,
          (prec, style, bk, c) => pr_patt_binder(
            flags~,
            pr_mt,
            prec,
            style,
            bk,
            c,
          ),
          (sep, is_open, withquote, bl) => pr_binders_gen(
            flags~,
            pr_mt,
            sep,
            is_open,
            withquote,
            bl,
          ),
          which,
          s,
          env,
        ),
        l_not,
      )
    }
    CGeneralization(bk, c) =>
      ret(_ => pr_generalization(bk, pr(@lib.mt, no_after, ltop, c)), latom)
    CPrim(p) => ret(_ => pr_prim_token(p), prec_of_prim_token(p))
    CDelimiters(depth, sc, a) =>
      ret(
        _ => pr_delimiters(
          depth,
          sc,
          pr(@lib.mt, Some(ldelim), LevelLe(ldelim), a),
        ),
        ldelim,
      )
    CArray(u, t, def, ty) =>
      ret(
        _ => {
          // OCaml's [++] chain evaluates right to left: the universe
          // instance first.
          let pu = pr_universe_instance_expr(u)
          let pty = pr_opt_type_spc(pr_mt, ty)
          let pdef = pr(@lib.mt, no_after, ltop, def)
          let pt = prvect_with_sep_r(
            () => @lib.str("; "),
            c => pr(@lib.mt, no_after, ltop, c),
            t[:],
          )
          @lib.hov(
            0,
            @lib.str("[| ") +
            pt +
            (if !t.is_empty() {
              @lib.str(" ")
            } else {
              @lib.mt()
            }) +
            @lib.str("|") +
            @lib.spc() +
            pdef +
            pty +
            @lib.str(" |]") +
            pu,
          )
        },
        0,
      )
  }
}

///|
/// [term_pr]: the printers used by [pr_constr_expr], [pr_lconstr_expr],
/// [pr_constr_pattern_expr] and [pr_lconstr_pattern_expr].
pub(all) struct TermPr {
  pr_constr_expr : (PpFlags, @kernel.Env, @engine.EvarMap, @interp.ConstrExpr) -> @lib.Pp raise
  pr_lconstr_expr : (PpFlags, @kernel.Env, @engine.EvarMap, @interp.ConstrExpr) -> @lib.Pp raise
  pr_constr_pattern_expr : (
    PpFlags,
    @kernel.Env,
    @engine.EvarMap,
    @interp.ConstrPatternExpr,
  ) -> @lib.Pp raise
  pr_lconstr_pattern_expr : (
    PpFlags,
    @kernel.Env,
    @engine.EvarMap,
    @interp.ConstrPatternExpr,
  ) -> @lib.Pp raise
}

///|
/// The fixpoint of [modular_constr_pr] (OCaml's first [pr]).
fn pr_sep(
  flags~ : PpFlags,
  sep : () -> @lib.Pp,
  lev_after : Int?,
  inherited : @interp.EntryRelativeLevel,
  a : @interp.ConstrExpr,
) -> @lib.Pp raise {
  modular_constr_pr(
    flags~,
    (sep, lev_after, inherited, a) => pr_sep(
      flags~,
      sep,
      lev_after,
      inherited,
      a,
    ),
    sep,
    lev_after,
    inherited,
    a,
  )
}

///|
/// [pr ~flags lev_after inherited a = pr ~flags mt lev_after inherited a]
fn pr_nosep(
  flags~ : PpFlags,
  lev_after : Int?,
  inherited : @interp.EntryRelativeLevel,
  a : @interp.ConstrExpr,
) -> @lib.Pp raise {
  pr_sep(flags~, @lib.mt, lev_after, inherited, a)
}

///|
/// The printer with the toplevel hack mimicking parsing ([@f] for an
/// explicit application without arguments), incidentally meaning that we
/// cannot use it correctly in a recursive loop if the current expr is
/// followed by other exprs which would be interpreted as arguments.
fn pr_hack(
  flags~ : PpFlags,
  lev_after : Int?,
  prec : @interp.EntryRelativeLevel,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise {
  match c.v {
    CAppExpl((f, us), Empty) => @lib.str("@") + pr_cref(f, us)
    _ => pr_nosep(flags~, lev_after, prec, c)
  }
}

///|
fn pr_expr(
  flags~ : PpFlags,
  _env : @kernel.Env,
  _sigma : @engine.EvarMap,
  lev_after : Int?,
  prec : @interp.EntryRelativeLevel,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise {
  pr_hack(flags~, lev_after, prec, c)
}

///|
fn pr_simpleconstr_env(
  flags : PpFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise {
  pr_expr(flags~, env, sigma, no_after, lsimpleconstr, c)
}

///|
fn pr_top_env(
  flags : PpFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise {
  pr_expr(flags~, env, sigma, no_after, ltop, c)
}

///|
/// [default_term_pr]
pub let default_term_pr : TermPr = {
  pr_constr_expr: (f, e, s, c) => pr_simpleconstr_env(f, e, s, c),
  pr_lconstr_expr: (f, e, s, c) => pr_top_env(f, e, s, c),
  pr_constr_pattern_expr: (f, e, s, c) => pr_simpleconstr_env(f, e, s, c),
  pr_lconstr_pattern_expr: (f, e, s, c) => pr_top_env(f, e, s, c),
}

///|
let term_pr : Ref[TermPr] = Ref(default_term_pr)

///|
/// [set_term_pr]
pub fn set_term_pr(p : TermPr) -> Unit {
  term_pr.val = p
}

///|
/// [pr_simpleconstr]: print at level "simpleconstr" (applications are
/// surrounded with parentheses), ensured not to be overridden, on the
/// contrary of [pr_constr_expr].
pub fn pr_simpleconstr(flags~ : PpFlags, c : @interp.ConstrExpr) -> @lib.Pp raise {
  pr_hack(flags~, no_after, lsimpleconstr, c)
}

///|
/// [pr_top]: print at level "top" (no parentheses), ensured not to be
/// overridden, on the contrary of [pr_lconstr_expr].
pub fn pr_top(flags~ : PpFlags, c : @interp.ConstrExpr) -> @lib.Pp raise {
  pr_hack(flags~, no_after, ltop, c)
}

///|
/// [pr_constr_expr_n]
pub fn pr_constr_expr_n(
  flags~ : PpFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : @interp.EntryRelativeLevel,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise {
  pr_expr(flags~, env, sigma, no_after, n, c)
}

///|
/// [pr_constr_expr]
pub fn pr_constr_expr(
  flags~ : PpFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise {
  (term_pr.val.pr_constr_expr)(flags, env, sigma, c)
}

///|
/// [pr_lconstr_expr]
pub fn pr_lconstr_expr(
  flags~ : PpFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise {
  (term_pr.val.pr_lconstr_expr)(flags, env, sigma, c)
}

///|
/// [pr_constr_pattern_expr]
pub fn pr_constr_pattern_expr(
  flags~ : PpFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.ConstrPatternExpr,
) -> @lib.Pp raise {
  (term_pr.val.pr_constr_pattern_expr)(flags, env, sigma, c)
}

///|
/// [pr_lconstr_pattern_expr]
pub fn pr_lconstr_pattern_expr(
  flags~ : PpFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.ConstrPatternExpr,
) -> @lib.Pp raise {
  (term_pr.val.pr_lconstr_pattern_expr)(flags, env, sigma, c)
}

///|
/// [pr_cases_pattern_expr]
pub fn pr_cases_pattern_expr(
  flags~ : PpFlags,
  c : @interp.CasesPatternExpr,
) -> @lib.Pp raise {
  pr_patt(
    flags~,
    (lev_after, prec, c) => pr_hack(flags~, lev_after, prec, c),
    no_after,
    ltop,
    c,
  )
}

///|
/// [pr_binders]
pub fn pr_binders(
  flags~ : PpFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@interp.LocalBinderExpr],
) -> @lib.Pp raise {
  pr_undelimited_binders(
    flags~,
    () => @lib.spc(),
    true,
    (lev_after, prec, c) => pr_expr(flags~, env, sigma, lev_after, prec, c),
    l,
  )
}

///|
/// [CompactedDecl.t]: a named declaration with the names of the following
/// declarations of the same type (and body) grouped with it.
pub(all) enum CompactedDecl {
  LocalAssum(@list.List[(@kernel.VarStatus?, (String, @kernel.Relevance))], @kernel.Constr)
  LocalDef(
    @list.List[(@kernel.VarStatus?, (String, @kernel.Relevance))],
    @kernel.Constr,
    @kernel.Constr
  )
}

///|
/// [CompactedDecl.of_named_decl]
pub fn CompactedDecl::of_named_decl(
  status : @kernel.VarStatus?,
  d : @kernel.NamedDecl,
) -> CompactedDecl {
  match d {
    NLocalAssum(id, r, t) => LocalAssum(@list.List([(status, (id, r))]), t)
    NLocalDef(id, r, v, t) => LocalDef(@list.List([(status, (id, r))]), v, t)
  }
}

///|
/// [CompactedDecl.to_tuple]
pub fn CompactedDecl::to_tuple(
  self : CompactedDecl,
) -> (@list.List[(String, @kernel.Relevance)], @kernel.Constr?, @kernel.Constr) {
  match self {
    LocalAssum(ids, t) => (ids.map(x => x.1), None, t)
    LocalDef(ids, b, t) => (ids.map(x => x.1), Some(b), t)
  }
}

///|
/// [compact_named_context sigma sign]: groups consecutive declarations with
/// the same type (and body); most recent declarations first.
pub fn compact_named_context(
  sigma : @engine.EvarMap,
  sign : @kernel.NamedContextVal,
) -> @list.List[CompactedDecl] {
  fn compact(
    l : @list.List[CompactedDecl],
    status : @kernel.VarStatus,
    decl : @kernel.NamedDecl,
  ) -> @list.List[CompactedDecl] {
    match (decl, l) {
      (NLocalAssum(i, r, t), Empty) =>
        @list.List([LocalAssum(@list.List([(Some(status), (i, r))]), t)])
      (NLocalDef(i, r, c, t), Empty) =>
        @list.List([LocalDef(@list.List([(Some(status), (i, r))]), c, t)])
      (NLocalAssum(i1, r1, t1), More(LocalAssum(li, t2), tail=q)) =>
        if @engine.eq_constr_e(sigma, t1, t2) {
          q.prepend(LocalAssum(li.prepend((Some(status), (i1, r1))), t2))
        } else {
          q
          .prepend(LocalAssum(li, t2))
          .prepend(LocalAssum(@list.List([(Some(status), (i1, r1))]), t1))
        }
      (NLocalDef(i1, r1, c1, t1), More(LocalDef(li, c2, t2), tail=q)) =>
        if @engine.eq_constr_e(sigma, c1, c2) &&
          @engine.eq_constr_e(sigma, t1, t2) {
          q.prepend(LocalDef(li.prepend((Some(status), (i1, r1))), c2, t2))
        } else {
          q
          .prepend(LocalDef(li, c2, t2))
          .prepend(LocalDef(@list.List([(Some(status), (i1, r1))]), c1, t1))
        }
      (NLocalAssum(i, r, t), q) =>
        q.prepend(LocalAssum(@list.List([(Some(status), (i, r))]), t))
      (NLocalDef(i, r, c, t), q) =>
        q.prepend(LocalDef(@list.List([(Some(status), (i, r))]), c, t))
    }
  }

  // [EConstr.fold_named_context_val]: from the oldest declaration
  let decls = sign.named_context_with_status().to_array()
  let mut ctx : @list.List[CompactedDecl] = @list.List([])
  for i = decls.length() - 1; i >= 0; i = i - 1 {
    let (status, d) = decls[i]
    ctx = compact(ctx, status, d)
  }
  ctx.map(d => match d {
    LocalAssum(ids, t) => LocalAssum(ids.rev(), t)
    LocalDef(ids, a, b) => LocalDef(ids.rev(), a, b)
  })
}
