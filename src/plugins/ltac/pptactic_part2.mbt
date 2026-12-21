// Port of plugins/ltac/pptactic.ml, part 2: the generic tactic printer
// ([pr_atom], [make_pr_tac]), the raw, globalized and atomic printers, the
// extra genarg printing rules and the registration of the generic argument
// printers (the [let () = ...] blocks, in [fn init]).
//
// Deviations (see also pptactic.mbt):
// * The record of printers ['a printer] is the private generic struct
//   [PptacPrinter] with the ten parameters of the Ltac AST (see
//   tacexpr.mbt); the local functions of [pr_atom] and [make_pr_tac] are
//   top-level [pptac_*] functions taking a context [PptacCtx].
// * The [tacexpr] component of the raw and globalized ASTs is a box
//   ([RTacexpr] / [GTacexpr], see tacexpr.mbt): [make_pr_tac] receives the
//   unboxing and boxing functions ([PptacCtx::unbox] / [box]) to look
//   through [Tacexp] as OCaml does.
// * The tagging functions ([tag_raw_tactic_expr], ...) are [do_not_tag]
//   upstream and are omitted.
// * [Pptactic.Internal.pr_tacvalue_ref] ([pptactic_pr_tacvalue_ref]) defaults to an
//   abort, as OCaml's [fun _ _ -> assert false].

///|
/// ['a printer]: a printer for tactics that polymorphically works on the
/// three "raw", "glob" and "typed" levels.
priv struct PptacPrinter[T, D, P, RP, C, R, N, O, X, L] {
  pr_tactic : (@interp.EntryRelativeLevel, X) -> @lib.Pp raise
  pr_constr : (@kernel.Env, @engine.EvarMap, T) -> @lib.Pp raise
  pr_lconstr : (@kernel.Env, @engine.EvarMap, T) -> @lib.Pp raise
  pr_dconstr : (@kernel.Env, @engine.EvarMap, D) -> @lib.Pp raise
  pr_red_pattern : (@kernel.Env, @engine.EvarMap, RP) -> @lib.Pp raise
  pr_lpattern : (@kernel.Env, @engine.EvarMap, P) -> @lib.Pp raise
  pr_constant : (C) -> @lib.Pp raise
  pr_reference : (R) -> @lib.Pp raise
  pr_name : (N) -> @lib.Pp raise
  pr_occvar : (O) -> @lib.Pp raise
  pr_generic : (
    @kernel.Env,
    @engine.EvarMap,
    @interp.EntryRelativeLevel,
    @pretyping.GenericArgument[L],
  ) -> @lib.Pp raise
  pr_extend : (
    Int32,
    MlTacticEntry,
    @list.List[GenTacticArg[T, D, P, RP, C, R, N, O, X, L]],
  ) -> @lib.Pp raise
  pr_alias : (
    Int32,
    @kernel.KerName,
    @list.List[GenTacticArg[T, D, P, RP, C, R, N, O, X, L]],
  ) -> @lib.Pp raise
  pr_user_red : (@kernel.Env, @engine.EvarMap, @tactics.UserRedExpr[L]) -> @lib.Pp raise
}

///|
/// The [strip_prod_binders] function given to [pr_atom].
type PptacStrip[T] = (Int32, T) -> (
  @list.List[(@list.List[@lib.CAst[@kernel.Name]], T)],
  T,
) raise

// pr_atom ---------------------------------------------------------------------

///|
/// [set_nth_name avoid n bll] of [pr_fix_tac].
fn[T] pptac_set_nth_name(
  avoid : @sorted_set.SortedSet[String],
  n : Int32,
  bll : @list.List[(@list.List[@lib.CAst[@kernel.Name]], T)],
) -> (String, @list.List[(@list.List[@lib.CAst[@kernel.Name]], T)]) raise {
  match bll {
    More((nal, ty), tail=bll) =>
      if n <= nal.length() {
        if n - 1 < 0 {
          raise Failure("List.chop")
        }
        let arr = nal.to_array()
        let bef = arr[0:n - 1].to_owned()
        let rest = arr[n - 1:].to_owned()
        match rest {
          [{ v: Name(id), .. }, ..] => (id, bll.prepend((nal, ty)))
          [{ loc, v: Anonymous, }, .. aft] => {
            let id = @engine.next_ident_away("y", avoid)
            let nal2 = bef
            nal2.push(@lib.CAst::make(loc?, @kernel.Name::Name(id)))
            nal2.append(aft.to_owned())
            (id, bll.prepend((@list.List(nal2), ty)))
          }
          _ => abort("Assert_failure: Pptactic.pr_fix_tac")
        }
      } else {
        let (id, bll2) = pptac_set_nth_name(avoid, n - nal.length(), bll)
        (id, bll2.prepend((nal, ty)))
      }
    Empty => abort("Assert_failure: Pptactic.pr_fix_tac")
  }
}

///|
/// [pr_fix_tac (id, n, c)] of [pr_atom].
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_fix_tac(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pr : PptacPrinter[T, D, P, RP, C, R, N, O, X, L],
  strip_prod_binders : PptacStrip[T],
  f : (String, Int32, T),
) -> @lib.Pp raise {
  let (id, n, c) = f
  let (bll, ty) = strip_prod_binders(n, c)
  let names = bll.fold(init=@sorted_set.SortedSet::empty(), (ln, b) => {
    let (nal, _) = b
    nal.fold(init=ln, (ln, na) => {
      match na.v {
        Name(id) => ln.insert(id)
        _ => ln
      }
    })
  })
  let (idarg, bll) = pptac_set_nth_name(names, n, bll)
  let annot = if names.length() == 1 {
    @lib.mt()
  } else {
    @lib.spc() +
    @lib.str("{") +
    pptac_keyword("struct") +
    @lib.spc() +
    @printing.pr_id(idarg) +
    @lib.str("}")
  }
  let pr_binder_fix = (b : (@list.List[@lib.CAst[@kernel.Name]], T)) => {
    // match t with
    // | CHole _ -> spc() ++ prlist_with_sep spc (pr_lname) nal
    // | _ ->
    let (nal, t) = b
    let pt = (pr.pr_lconstr)(env, sigma, t)
    let s = @lib.prlist_with_sep(@lib.spc, @printing.pr_lname, nal) +
      @lib.str(":") +
      pt
    @lib.spc() + @lib.hov(1, @lib.str("(") + s + @lib.str(")"))
  }
  let pty = {
    let p = (pr.pr_lconstr)(env, sigma, ty)
    @lib.spc() + p
  }
  let pbll = prlist_r(pr_binder_fix, bll)
  @lib.hov(
    1,
    @lib.str("(") +
    @printing.pr_id(id) +
    pbll +
    annot +
    @lib.str(" :") +
    pty +
    @lib.str(")"),
  )
}

///|
/// [pr_atom env sigma pr strip_prod_binders tag_atom] (that is, its
/// [pr_atom1]).
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_atom(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pr : PptacPrinter[T, D, P, RP, C, R, N, O, X, L],
  strip_prod_binders : PptacStrip[T],
  a : GenAtomicTacticExpr[T, D, P, RP, C, R, N, O, X, L],
) -> @lib.Pp raise {
  let prc = (c : T) => (pr.pr_constr)(env, sigma, c)
  let prlc = (c : T) => (pr.pr_lconstr)(env, sigma, c)
  let prdc = (c : D) => (pr.pr_dconstr)(env, sigma, c)
  let pr_with_bindings = (cb : @proofs.WithBindings[T]) => {
    pptac_pr_with_bindings(prc, prlc, cb)
  }
  let pr_with_bindings_arg = (cb : WithBindingsArg[T]) => {
    pptac_pr_with_bindings_arg(prc, prlc, cb)
  }
  let pr_red_expr_ = (
    r : @tactics.RedExprGen[T, C, RP, O, @tactics.UserRedExpr[L]],
  ) => {
    pr_red_expr(
      env,
      sigma,
      (
        pr.pr_constr,
        pr.pr_lconstr,
        pr.pr_constant,
        pr.pr_red_pattern,
        pr.pr_occvar,
        pr.pr_user_red,
      ),
      r,
    )
  }
  let pr_lconstrarg = (c : T) => {
    let p = prlc(c)
    @lib.spc() + p
  }
  let pr_intarg = (n : Int32) => @lib.spc() + @lib.int(n)
  // Some printing combinators
  let pr_eliminator = (cb : @proofs.WithBindings[T]) => {
    let p = pptac_pr_arg(pr_with_bindings, cb)
    pptac_keyword("using") + p
  }
  let pr_cofix_tac = (x : (String, T)) => {
    let (id, c) = x
    let pc = pr_lconstrarg(c)
    @lib.hov(
      1,
      @lib.str("(") + @printing.pr_id(id) + @lib.str(" :") + pc + @lib.str(")"),
    )
  }
  let pr_tactic_ltactical = (t : X) => {
    (pr.pr_tactic)(LevelLe(pptac_ltactical), t)
  }
  match a {
    // Basic tactics
    TacIntroPattern(false, Empty) => pptac_primitive("intros")
    TacIntroPattern(true, Empty) => pptac_primitive("eintros")
    TacIntroPattern(ev, p) => {
      let pp = match p {
        More({ v: IntroForthcoming(false), .. }, tail=Empty) => @lib.mt()
        _ => {
          let pl = prlist_with_sep_r(
            @lib.spc,
            x => pptac_misc_pr_intro_pattern(prdc, x),
            p,
          )
          @lib.spc() + pl
        }
      }
      @lib.hov(1, pptac_primitive(if ev { "eintros" } else { "intros" }) + pp)
    }
    TacApply(a, ev, cb, inhyp) => {
      let pin = pptac_pr_non_empty_arg(
        x => pptac_pr_in_hyp_as(prdc, pr.pr_name, x),
        inhyp,
      )
      let pcb = prlist_with_sep_r(@lib.pr_comma, pr_with_bindings_arg, cb)
      @lib.hov(
        1,
        (if a { @lib.mt() } else { pptac_primitive("simple ") }) +
        pptac_primitive(pptac_with_evars(ev, "apply")) +
        @lib.spc() +
        pcb +
        pin,
      )
    }
    TacElim(ev, cb, cbo) => {
      let pcbo = pptac_pr_opt(pr_eliminator, cbo)
      let pcb = pptac_pr_arg(pr_with_bindings_arg, cb)
      @lib.hov(1, pptac_primitive(pptac_with_evars(ev, "elim")) + pcb + pcbo)
    }
    TacCase(ev, cb) => {
      let pcb = pr_with_bindings_arg(cb)
      @lib.hov(
        1,
        pptac_primitive(pptac_with_evars(ev, "case")) + @lib.spc() + pcb,
      )
    }
    TacMutualFix(id, n, l) => {
      let pl = prlist_with_sep_r(
        @lib.spc,
        f => pptac_pr_fix_tac(env, sigma, pr, strip_prod_binders, f),
        l,
      )
      @lib.hov(
        1,
        pptac_primitive("fix") +
        @lib.spc() +
        @printing.pr_id(id) +
        pr_intarg(n) +
        @lib.spc() +
        pptac_keyword("with") +
        @lib.spc() +
        pl,
      )
    }
    TacMutualCofix(id, l) => {
      let pl = prlist_with_sep_r(@lib.spc, pr_cofix_tac, l)
      @lib.hov(
        1,
        pptac_primitive("cofix") +
        @lib.spc() +
        @printing.pr_id(id) +
        @lib.spc() +
        pptac_keyword("with") +
        @lib.spc() +
        pl,
      )
    }
    TacAssert(ev, b, Some(tac), ipat, c) => {
      let pby = pptac_pr_non_empty_arg(
        t => pptac_pr_by_tactic(pr_tactic_ltactical, t),
        tac,
      )
      let pa = pptac_pr_assumption(prc, prdc, prlc, ipat, c)
      let name = if b {
        if ev {
          "eassert"
        } else {
          "assert"
        }
      } else if ev {
        "eenough"
      } else {
        "enough"
      }
      @lib.hov(1, pptac_primitive(name) + pa + pby)
    }
    TacAssert(ev, _, None, ipat, c) => {
      let pa = pptac_pr_assertion(prc, prdc, prlc, ipat, c)
      @lib.hov(
        1,
        pptac_primitive(if ev { "epose proof" } else { "pose proof" }) + pa,
      )
    }
    TacGeneralize(l) => {
      let pl = prlist_with_sep_r(
        @lib.pr_comma,
        x => {
          let (cl, na) = x
          let pna = pptac_pr_as_name(na)
          let pcl = pr_with_occurrences(pr.pr_occvar, prc, cl)
          pcl + pna
        },
        l,
      )
      @lib.hov(1, pptac_primitive("generalize") + @lib.spc() + pl)
    }
    TacLetTac(ev, na, c, cl, true, _) if @pretyping.is_nowhere(cl) => {
      let pp = pptac_pr_pose(prc, prlc, na, c)
      @lib.hov(1, pptac_primitive(if ev { "epose" } else { "pose" }) + pp)
    }
    TacLetTac(ev, na, c, cl, b, e) => {
      let pcl = pptac_pr_non_empty_arg(
        x => pr_clauses(Some(b), pr.pr_name, x),
        cl,
      )
      let pe = @lib.pr_opt(p => pptac_pr_eqn_ipat(p) + @lib.spc(), e)
      let pp = if b {
        pptac_pr_pose(prc, prlc, na, c)
      } else {
        pptac_pr_pose_as_style(prc, na, c)
      }
      let name = if b {
        if ev {
          "eset"
        } else {
          "set"
        }
      } else if ev {
        "eremember"
      } else {
        "remember"
      }
      @lib.hov(1, pptac_primitive(name) + pp + pe + pcl)
    }

    // Derived basic tactics
    TacInductionDestruct(isrec, ev, (l, el)) => {
      let pel = pptac_pr_opt(pr_eliminator, el)
      let pl = prlist_with_sep_r(
        @lib.pr_comma,
        x => {
          let (h, ids, cl) = x
          let pcl = pptac_pr_opt(c => pr_clauses(None, pr.pr_name, c), cl)
          let pids = pptac_pr_non_empty_arg(
            n => pptac_pr_with_induction_names(prdc, n),
            ids,
          )
          let ph = pptac_pr_destruction_arg(prdc, prdc, h)
          ph + pids + pcl
        },
        l,
      )
      @lib.hov(
        1,
        pptac_primitive(
          pptac_with_evars(ev, if isrec { "induction" } else { "destruct" }),
        ) +
        @lib.spc() +
        pl +
        pel,
      )
    }

    // Conversion
    TacReduce(r, h) => {
      let ph = pptac_pr_non_empty_arg(
        x => pr_clauses(Some(true), pr.pr_name, x),
        h,
      )
      let pr_ = pr_red_expr_(r)
      @lib.hov(1, pr_ + ph)
    }
    TacChange(check, op, c, h) => {
      let name = if check { "change" } else { "change_no_check" }
      let ph = pptac_pr_non_empty_arg(
        x => pr_clauses(Some(true), pr.pr_name, x),
        h,
      )
      let pc = prdc(c)
      let pop = match op {
        None => @lib.mt()
        Some(p) => {
          let pp = (pr.pr_red_pattern)(env, sigma, p)
          pp + @lib.spc() + pptac_keyword("with") + @lib.spc()
        }
      }
      @lib.hov(1, pptac_primitive(name) + @lib.brk(1, 1) + pop + pc + ph)
    }

    // Equality and inversion
    TacRewrite(ev, l, cl, tac) => {
      let ptac = pptac_pr_non_empty_arg(
        t => pptac_pr_by_tactic(pr_tactic_ltactical, t),
        tac,
      )
      let pcl = pptac_pr_non_empty_arg(
        x => pr_clauses(Some(true), pr.pr_name, x),
        cl,
      )
      let pl = prlist_with_sep_r(
        () => @lib.str(",") + @lib.spc(),
        x => {
          let (b, m, c) = x
          let pc = pptac_pr_with_bindings_arg(prdc, prdc, c)
          let pm = pptac_pr_multi(m)
          pptac_pr_orient(b) + pm + pc
        },
        l,
      )
      @lib.hov(
        1,
        pptac_primitive(pptac_with_evars(ev, "rewrite")) +
        @lib.spc() +
        pl +
        pcl +
        ptac,
      )
    }
    TacInversion(DepInversion(k, c, ids), hyp) => {
      let pc = pptac_pr_with_constr(prc, c)
      let pids = pptac_pr_with_inversion_names(prdc, ids)
      @lib.hov(
        1,
        pptac_primitive("dependent ") +
        pptac_pr_inversion_kind(k) +
        @lib.spc() +
        pr_quantified_hypothesis(hyp) +
        pids +
        pc,
      )
    }
    TacInversion(NonDepInversion(k, cl, ids), hyp) => {
      let pcl = pptac_pr_non_empty_arg(
        l => pptac_pr_simple_hyp_clause(pr.pr_name, l),
        cl,
      )
      let pids = pptac_pr_non_empty_arg(
        i => pptac_pr_with_inversion_names(prdc, i),
        ids,
      )
      @lib.hov(
        1,
        pptac_pr_inversion_kind(k) +
        @lib.spc() +
        pr_quantified_hypothesis(hyp) +
        pids +
        pcl,
      )
    }
    TacInversion(InversionUsing(c, cl), hyp) => {
      let pcl = pptac_pr_non_empty_arg(
        l => pptac_pr_simple_hyp_clause(pr.pr_name, l),
        cl,
      )
      let pc = prc(c)
      @lib.hov(
        1,
        pptac_primitive("inversion") +
        @lib.spc() +
        pr_quantified_hypothesis(hyp) +
        @lib.spc() +
        pptac_keyword("using") +
        @lib.spc() +
        pc +
        pcl,
      )
    }
  }
}

// make_pr_tac -----------------------------------------------------------------

///|
/// The arguments of [make_pr_tac env sigma pr strip_prod_binders], with the
/// unboxing and boxing functions of the [tacexpr] component.
priv struct PptacCtx[T, D, P, RP, C, R, N, O, X, L] {
  env : @kernel.Env
  sigma : @engine.EvarMap
  pr : PptacPrinter[T, D, P, RP, C, R, N, O, X, L]
  strip : PptacStrip[T]
  unbox : (X) -> GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]
  box : (GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]) -> X
}

///|
/// [extract_binders] of [make_pr_tac].
fn[T, D, P, RP, C, R, N, O, X, L] pptac_extract_binders(
  ctx : PptacCtx[T, D, P, RP, C, R, N, O, X, L],
  t : GenTacticArg[T, D, P, RP, C, R, N, O, X, L],
) -> (@list.List[@kernel.Name], GenTacticArg[T, D, P, RP, C, R, N, O, X, L]) {
  match t {
    Tacexp(x) =>
      match (ctx.unbox)(x).v {
        TacFun((lvar, body)) => (lvar, Tacexp((ctx.box)(body)))
        _ => (@list.List([]), t)
      }
    _ => (@list.List([]), t)
  }
}

///|
/// [pr_let_clause pr_gen pr_arg (na, (bl, t))]
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_let_clause(
  ctx : PptacCtx[T, D, P, RP, C, R, N, O, X, L],
  na : @lib.CAst[@kernel.Name],
  bl : @list.List[@kernel.Name],
  t : GenTacticArg[T, D, P, RP, C, R, N, O, X, L],
) -> @lib.Pp raise {
  let pr_gen = (
    l : @interp.EntryRelativeLevel,
    arg : @pretyping.GenericArgument[L],
  ) => (ctx.pr.pr_generic)(ctx.env, ctx.sigma, l, arg)
  let pr = (a : GenTacticArg[T, D, P, RP, C, R, N, O, X, L]) => {
    match a {
      TacGeneric(_, arg) => {
        let name = pptac_string_of_genarg_arg(
          @pretyping.Genarg::genarg_tag(arg),
        )
        if name == "unit" || name == "int" {
          // Hard-wired parsing rules
          pr_gen(ltop, arg)
        } else {
          let p = pr_gen(ltop, arg)
          @lib.str(name) + @lib.str(":") + @lib.surround(p)
        }
      }
      _ => pptac_pr_tac(ctx, ltop, @lib.CAst::make(TacArg(t)))
    }
  }
  let pt = pr(t)
  @lib.hov(
    2,
    @printing.pr_lname(na) +
    @lib.prlist(pptac_pr_funvar, bl) +
    @lib.str(" :=") +
    @lib.spc() +
    @lib.hov(2, pt),
  )
}

///|
/// [pr_let_clauses recflag pr_gen pr l]
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_let_clauses(
  ctx : PptacCtx[T, D, P, RP, C, R, N, O, X, L],
  recflag : Bool,
  l : @list.List[
    (
      @lib.CAst[@kernel.Name],
      (@list.List[@kernel.Name], GenTacticArg[T, D, P, RP, C, R, N, O, X, L]),
    ),
  ],
) -> @lib.Pp raise {
  let pl = prlist_with_sep_r(
    () => @lib.spc() + @lib.str("with "),
    x => {
      let (na, (bl, t)) = x
      pptac_pr_let_clause(ctx, na, bl, t)
    },
    l,
  )
  @lib.hov(
    2,
    @lib.v(0, @lib.str(if recflag { "let rec " } else { "let " }) + pl) +
    @lib.spc() +
    @lib.str("in"),
  )
}

///|
/// [pr_tac inherited tac] of [make_pr_tac].
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_tac(
  ctx : PptacCtx[T, D, P, RP, C, R, N, O, X, L],
  inherited : @interp.EntryRelativeLevel,
  tac : GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
) -> @lib.Pp raise {
  let env = ctx.env
  let sigma = ctx.sigma
  let pr = ctx.pr
  let pr_tac = (
    l : @interp.EntryRelativeLevel,
    t : GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
  ) => pptac_pr_tac(ctx, l, t)
  let pr_tac_top = (t : GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]) => {
    pptac_pr_tac(ctx, ltop, t)
  }
  let pr_tactical = (t : GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]) => {
    pptac_pr_tac(ctx, LevelLe(pptac_ltactical), t)
  }
  let loc = tac.loc
  let (strm, prec) = match tac.v {
    TacAbstract(t, None) => {
      let p = pr_tac(LevelLt(pptac_labstract), t)
      (pptac_keyword("abstract ") + p, pptac_labstract)
    }
    TacAbstract(t, Some(s)) => {
      let p = pr_tac(LevelLt(pptac_labstract), t)
      (
        @lib.hov(
          0,
          pptac_keyword("abstract") +
          @lib.str(" (") +
          p +
          @lib.str(")") +
          @lib.spc() +
          pptac_keyword("using") +
          @lib.spc() +
          @printing.pr_id(s),
        ),
        pptac_labstract,
      )
    }
    TacLetIn(recflag, llc, u) => {
      let llc = llc.map(x => {
        let (id, t) = x
        (id, pptac_extract_binders(ctx, t))
      })
      let pu = pr_tac(LevelLe(pptac_llet), u)
      let pl = pptac_pr_let_clauses(ctx, recflag, llc)
      (@lib.v(0, pl + @lib.spc() + pu), pptac_llet)
    }
    TacMatch(lz, t, lrul) => {
      let prules = prlist_r(
        r => {
          let p = pr_match_rule(
            true,
            pr_tac_top,
            p => (pr.pr_lpattern)(env, sigma, p),
            r,
          )
          @lib.fnl() + @lib.str("| ") + p
        },
        lrul,
      )
      let pt = pr_tac_top(t)
      (
        @lib.hov(
          0,
          pptac_pr_lazy(lz) +
          pptac_keyword("match") +
          @lib.spc() +
          pt +
          @lib.spc() +
          pptac_keyword("with") +
          prules +
          @lib.fnl() +
          pptac_keyword("end"),
        ),
        pptac_lmatch,
      )
    }
    TacMatchGoal(lz, lr, lrul) => {
      let prules = prlist_r(
        r => {
          let p = pr_match_rule(
            false,
            pr_tac_top,
            p => (pr.pr_lpattern)(env, sigma, p),
            r,
          )
          @lib.fnl() + @lib.str("| ") + p
        },
        lrul,
      )
      (
        @lib.hov(
          0,
          pptac_pr_lazy(lz) +
          pptac_keyword(
            if lr {
              "match reverse goal with"
            } else {
              "match goal with"
            },
          ) +
          prules +
          @lib.fnl() +
          pptac_keyword("end"),
        ),
        pptac_lmatch,
      )
    }
    TacFun((lvar, body)) => {
      let pb = pr_tac(LevelLe(pptac_lfun), body)
      (
        @lib.hov(
          2,
          pptac_keyword("fun") +
          @lib.prlist(pptac_pr_funvar, lvar) +
          @lib.str(" =>") +
          @lib.spc() +
          pb,
        ),
        pptac_lfun,
      )
    }
    TacThens(t, tl) => {
      let ptl = pptac_pr_seq_body(x => pptac_pr_opt_tactic(pr_tac_top, x), tl)
      let pt = pr_tac(LevelLe(pptac_lseq), t)
      (@lib.hov(1, pt + pptac_pr_then() + @lib.spc() + ptl), pptac_lseq)
    }
    TacThen(t1, t2) => {
      let p2 = pr_tac(LevelLt(pptac_lseq), t2)
      let p1 = pr_tac(LevelLe(pptac_lseq), t1)
      (@lib.hov(1, p1 + pptac_pr_then() + @lib.spc() + p2), pptac_lseq)
    }
    TacDispatch(tl) => (pptac_pr_dispatch(pr_tac_top, tl), pptac_lseq)
    TacExtendTac(tf, t, tr) =>
      (pptac_pr_tac_extend(pr_tac_top, tf, t, tr), pptac_lseq)
    TacThens3parts(t1, tf, t2, tl) => {
      let pthen = pptac_pr_then_gen(pr_tac_top, tf, t2, tl)
      let p1 = pr_tac(LevelLe(pptac_lseq), t1)
      (@lib.hov(1, p1 + pptac_pr_then() + @lib.spc() + pthen), pptac_lseq)
    }
    TacTry(t) => {
      let p = pr_tactical(t)
      (@lib.hov(1, pptac_keyword("try") + @lib.spc() + p), pptac_ltactical)
    }
    TacDo(n, t) => {
      let p = pr_tactical(t)
      (
        @lib.hov(
          1,
          @lib.str("do") +
          @lib.spc() +
          @printing.pr_or_var(@lib.int, n) +
          @lib.spc() +
          p,
        ),
        pptac_ltactical,
      )
    }
    TacTimeout(n, t) => {
      let p = pr_tactical(t)
      (
        @lib.hov(
          1,
          pptac_keyword("timeout ") +
          @printing.pr_or_var(@lib.int, n) +
          @lib.spc() +
          p,
        ),
        pptac_ltactical,
      )
    }
    TacTime(s, t) => {
      let p = pr_tactical(t)
      (
        @lib.hov(
          1,
          pptac_keyword("time") + @lib.pr_opt(@lib.qstring, s) + @lib.spc() + p,
        ),
        pptac_ltactical,
      )
    }
    TacRepeat(t) => {
      let p = pr_tactical(t)
      (@lib.hov(1, pptac_keyword("repeat") + @lib.spc() + p), pptac_ltactical)
    }
    TacProgress(t) => {
      let p = pr_tactical(t)
      (@lib.hov(1, pptac_keyword("progress") + @lib.spc() + p), pptac_ltactical)
    }
    TacOr(t1, t2) => {
      let p2 = pr_tac(LevelLe(pptac_lorelse), t2)
      let p1 = pr_tac(LevelLt(pptac_lorelse), t1)
      (
        @lib.hov(1, p1 + @lib.spc() + @lib.str("+") + @lib.brk(1, 1) + p2),
        pptac_lorelse,
      )
    }
    TacOnce(t) => {
      let p = pr_tactical(t)
      (@lib.hov(1, pptac_keyword("once") + @lib.spc() + p), pptac_ltactical)
    }
    TacExactlyOnce(t) => {
      let p = pr_tactical(t)
      (
        @lib.hov(1, pptac_keyword("exactly_once") + @lib.spc() + p),
        pptac_ltactical,
      )
    }
    TacIfThenCatch(t, tt, te) => {
      let pte = pr_tactical(te)
      let ptt = pr_tactical(tt)
      let pt = pr_tactical(t)
      (
        @lib.hov(
          1,
          @lib.str("tryif") +
          @lib.spc() +
          pt +
          @lib.brk(1, 1) +
          @lib.str("then") +
          @lib.spc() +
          ptt +
          @lib.brk(1, 1) +
          @lib.str("else") +
          @lib.spc() +
          pte +
          @lib.brk(1, 1),
        ),
        pptac_ltactical,
      )
    }
    TacOrelse(t1, t2) => {
      let p2 = pr_tac(LevelLe(pptac_lorelse), t2)
      let p1 = pr_tac(LevelLt(pptac_lorelse), t1)
      (
        @lib.hov(1, p1 + @lib.spc() + @lib.str("||") + @lib.brk(1, 1) + p2),
        pptac_lorelse,
      )
    }
    TacFail(g, n, l) => {
      let arg = match n {
        ArgArg(0) => @lib.mt()
        _ =>
          pptac_pr_arg(
            (x : @pretyping.OrVar[Int32]) => @printing.pr_or_var(@lib.int, x),
            n,
          )
      }
      let name = match g {
        TacGlobal => pptac_keyword("gfail")
        TacLocal => pptac_keyword("fail")
      }
      let pl = prlist_r(
        t => pptac_pr_arg(t => pptac_pr_message_token(pr.pr_name, t), t),
        l,
      )
      (@lib.hov(1, name + arg + pl), pptac_latom)
    }
    TacFirst(tl) => {
      let p = pptac_pr_seq_body(pr_tac_top, tl)
      (pptac_keyword("first") + @lib.spc() + p, pptac_llet)
    }
    TacSolve(tl) => {
      let p = pptac_pr_seq_body(pr_tac_top, tl)
      (pptac_keyword("solve") + @lib.spc() + p, pptac_llet)
    }
    TacSelect(s, tac) => {
      let p = pr_tac_top(tac)
      (pr_goal_selector(toplevel=false, s) + @lib.spc() + p, pptac_ltactical)
    }
    TacId(l) => {
      let pl = prlist_r(
        t => pptac_pr_arg(t => pptac_pr_message_token(pr.pr_name, t), t),
        l,
      )
      (@lib.hov(2, pptac_keyword("idtac") + pl), pptac_latom)
    }
    TacAtom(t) => {
      let p = pptac_pr_atom(env, sigma, pr, ctx.strip, t)
      (@printing.pr_with_comments(loc?, @lib.hov(1, p)), pptac_ltatom)
    }
    TacArg(Tacexp(e)) => (pr_tac(inherited, (ctx.unbox)(e)), pptac_latom)
    TacArg(ConstrMayEval(ConstrTerm(c))) => {
      let p = (pr.pr_constr)(env, sigma, c)
      (pptac_keyword("constr:") + p, pptac_latom)
    }
    TacArg(ConstrMayEval(c)) =>
      (
        pr_may_eval(
          env,
          sigma,
          pr.pr_constr,
          pr.pr_lconstr,
          pr.pr_constant,
          pr.pr_red_pattern,
          pr.pr_occvar,
          pr.pr_user_red,
          c,
        ),
        pptac_leval,
      )
    TacArg(TacFreshId(l)) =>
      (pptac_primitive("fresh") + pptac_pr_fresh_ids(l), pptac_latom)
    TacArg(TacGeneric(isquot, arg)) => {
      let p = (pr.pr_generic)(
        env,
        sigma,
        if isquot is Some(_) {
          ltop
        } else {
          inherited
        },
        arg,
      )
      let pp = match isquot {
        Some(name) => @lib.str(name) + @lib.str(":(") + p + @lib.str(")")
        None => p
      }
      (pp, pptac_latom)
    }
    TacArg(TacCall({ v: (f, Empty), .. })) =>
      ((pr.pr_reference)(f), pptac_latom)
    TacArg(TacCall({ loc, v: (f, l), })) => {
      let pl = prlist_with_sep_r(@lib.spc, a => pptac_pr_tacarg(ctx, a), l)
      let pf = (pr.pr_reference)(f)
      (
        @printing.pr_with_comments(loc?, @lib.hov(1, pf + @lib.spc() + pl)),
        pptac_lcall,
      )
    }
    TacArg(a) => (pptac_pr_tacarg(ctx, a), pptac_latom)
    TacML(s, l) =>
      (@printing.pr_with_comments(loc?, (pr.pr_extend)(1, s, l)), pptac_lcall)
    TacAlias(kn, l) =>
      (
        @printing.pr_with_comments(
          loc?,
          (pr.pr_alias)(pptac_level_of(inherited), kn, l),
        ),
        pptac_latom,
      )
  }
  if @interp.prec_less(prec, inherited) {
    strm
  } else {
    @lib.str("(") + strm + @lib.str(")")
  }
}

///|
/// [pr_tacarg] of [make_pr_tac].
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_tacarg(
  ctx : PptacCtx[T, D, P, RP, C, R, N, O, X, L],
  a : GenTacticArg[T, D, P, RP, C, R, N, O, X, L],
) -> @lib.Pp raise {
  let pr = ctx.pr
  match a {
    Reference(r) => (pr.pr_reference)(r)
    ConstrMayEval(c) =>
      pr_may_eval(
        ctx.env,
        ctx.sigma,
        pr.pr_constr,
        pr.pr_lconstr,
        pr.pr_constant,
        pr.pr_red_pattern,
        pr.pr_occvar,
        pr.pr_user_red,
        c,
      )
    TacFreshId(l) => pptac_keyword("fresh") + pptac_pr_fresh_ids(l)
    TacPretype(c) => {
      let p = (pr.pr_constr)(ctx.env, ctx.sigma, c)
      pptac_keyword("type_term") + p
    }
    TacNumgoals => pptac_keyword("numgoals")
    TacGeneric(Some(_), _) as a =>
      pptac_pr_tac(ctx, ltop, @lib.CAst::make(TacArg(a)))
    TacCall(_) | Tacexp(_) | TacGeneric(_, _) => {
      let p = pptac_pr_tac(ctx, ltop, @lib.CAst::make(TacArg(a)))
      @lib.hov(0, pptac_keyword("ltac:") + @lib.surround(p))
    }
  }
}

// The raw, globalized and atomic printers -----------------------------------

///|
/// [strip_prod_binders_glob_constr n (ty, _)]
fn pptac_strip_prod_binders_glob_constr(
  n : Int32,
  ty : @interp.GlobConstrAndExpr,
) -> (
  @list.List[(@list.List[@lib.CAst[@kernel.Name]], @interp.GlobConstrAndExpr)],
  @interp.GlobConstrAndExpr,
) raise {
  let mut acc = @list.List([])
  let mut n = n
  let mut ty = ty.0
  while n != 0 {
    match ty.get() {
      GProd(na, _, Explicit, a, b) => {
        acc = acc.prepend(
          (@list.List::singleton(@lib.CAst::make(na)), (a, None)),
        )
        n = n - 1
        ty = b
      }
      _ =>
        @lib.user_err(
          @lib.str("Cannot translate fix tactic: not enough products"),
        )
    }
  }
  (acc.rev(), (ty, None))
}

///|
/// [strip_prod_binders_constr n ty]
fn pptac_strip_prod_binders_constr(
  n : Int32,
  ty : @kernel.Constr,
) -> (
  @list.List[(@list.List[@lib.CAst[@kernel.Name]], @kernel.Constr)],
  @kernel.Constr,
) raise {
  let mut acc = @list.List([])
  let mut n = n
  let mut ty = ty
  while n != 0 {
    match ty.kind() {
      KProd(na, a, b) => {
        acc = acc.prepend((@list.List::singleton(@lib.CAst::make(na.name)), a))
        n = n - 1
        ty = b
      }
      _ =>
        @lib.user_err(
          @lib.str("Cannot translate fix tactic: not enough products"),
        )
    }
  }
  (acc.rev(), ty)
}

///|
/// [pr_raw_tactic_level env sigma lev t]
pub fn pr_raw_tactic_level(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lev : @interp.EntryRelativeLevel,
  t : RawTacticExpr,
) -> @lib.Pp raise {
  let prtac = (l : @interp.EntryRelativeLevel, t : RawTacticExpr) => {
    pr_raw_tactic_level(env, sigma, l, t)
  }
  let pr : PptacPrinter[
    RTrm,
    RTrm,
    RPat,
    RPat,
    RCst,
    RRef,
    RNam,
    ROccvar,
    RTacexpr,
    @pretyping.RLevel,
  ] = {
    pr_tactic: (l, t) => pr_raw_tactic_level(env, sigma, l, t.0),
    pr_constr: (env, sigma, c) => pptac_pr_constr_expr(env, sigma, c),
    pr_dconstr: (env, sigma, c) => pptac_pr_constr_expr(env, sigma, c),
    pr_lconstr: (env, sigma, c) => pptac_pr_lconstr_expr(env, sigma, c),
    pr_red_pattern: (env, sigma, c) => pptac_pr_constr_expr(env, sigma, c),
    pr_lpattern: (env, sigma, c) => pptac_pr_lconstr_pattern_expr(env, sigma, c),
    pr_constant: c => @printing.pr_or_by_notation(@printing.pr_qualid, c),
    pr_reference: r => @printing.pr_qualid(r),
    pr_name: n => @printing.pr_lident(n),
    pr_occvar: o => @printing.pr_or_var(@lib.int, o),
    pr_generic: (env, sigma, level, v) => {
      @printing.pr_raw_generic(env, sigma, level~, v)
    },
    pr_extend: (lev, ml, args) => pptac_pr_extend_rec(prtac, lev, ml, args),
    pr_alias: (lev, key, args) => pptac_pr_alias_rec(prtac, lev, key, args),
    pr_user_red: (env, sigma, u) => @tactics.pr_raw_user_red_expr(env, sigma, u),
  }
  pptac_pr_tac(
    {
      env,
      sigma,
      pr,
      strip: (n, c) => pptac_strip_prod_binders_expr(n, c),
      unbox: x => x.0,
      box: t => RTacexpr(t),
    },
    lev,
    t,
  )
}

///|
/// [pr_raw_tactic env sigma t]
pub fn pr_raw_tactic(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : RawTacticExpr,
) -> @lib.Pp raise {
  pr_raw_tactic_level(env, sigma, ltop, t)
}

///|
/// [pr_and_constr_expr pr (c, _)]
fn[A, B] pptac_pr_and_constr_expr(
  pr : (A) -> @lib.Pp raise,
  c : (A, B),
) -> @lib.Pp raise {
  pr(c.0)
}

///|
/// [pr_glob_constr_pptac env sigma c]
fn pptac_pr_glob_constr_pptac(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @pretyping.GlobConstr,
) -> @lib.Pp raise {
  @printing.pr_glob_constr_env(env, sigma, c)
}

///|
/// [pr_lglob_constr_pptac env sigma c]
fn pptac_pr_lglob_constr_pptac(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @pretyping.GlobConstr,
) -> @lib.Pp raise {
  @printing.pr_lglob_constr_env(env, sigma, c)
}

///|
/// [pr_glob_tactic_level env n t]
fn pptac_pr_glob_tactic_level(
  env : @kernel.Env,
  lev : @interp.EntryRelativeLevel,
  t : GlobTacticExpr,
) -> @lib.Pp raise {
  let prtac = (l : @interp.EntryRelativeLevel, t : GlobTacticExpr) => {
    pptac_pr_glob_tactic_level(env, l, t)
  }
  let pr : PptacPrinter[
    GTrm,
    GTrm,
    GPat,
    GTrm,
    GCst,
    GRef,
    GNam,
    GOccvar,
    GTacexpr,
    @pretyping.GLevel,
  ] = {
    pr_tactic: (l, t) => pptac_pr_glob_tactic_level(env, l, t.0),
    pr_constr: (env, sigma, c) => @printing.pr_glob_constr_env(env, sigma, c.0),
    pr_dconstr: (env, sigma, c) => @printing.pr_glob_constr_env(env, sigma, c.0),
    pr_lconstr: (env, sigma, c) => {
      @printing.pr_lglob_constr_env(env, sigma, c.0)
    },
    pr_red_pattern: (env, sigma, c) => {
      @printing.pr_glob_constr_env(env, sigma, c.0)
    },
    pr_constant: c => {
      @printing.pr_or_var(
        x => pr_and_short_name(r => pr_evaluable_reference_env(env, r), x),
        c,
      )
    },
    pr_lpattern: (env, sigma, p) => {
      @printing.pr_lglob_constr_env(env, sigma, p.1.0)
    },
    pr_reference: r => {
      pptac_pr_ltac_or_var(
        x => @printing.pr_located(kn => pr_ltac_constant(kn), x),
        r,
      )
    },
    pr_name: n => @printing.pr_lident(n),
    pr_occvar: o => @printing.pr_or_var(@lib.int, o),
    pr_generic: (env, sigma, level, v) => {
      @printing.pr_glb_generic(env, sigma, level~, v)
    },
    pr_extend: (lev, ml, args) => pptac_pr_extend_rec(prtac, lev, ml, args),
    pr_alias: (lev, key, args) => pptac_pr_alias_rec(prtac, lev, key, args),
    pr_user_red: (env, sigma, u) => {
      @tactics.pr_glob_user_red_expr(env, sigma, u)
    },
  }
  pptac_pr_tac(
    {
      env,
      sigma: @engine.EvarMap::from_env(env),
      pr,
      strip: (n, c) => pptac_strip_prod_binders_glob_constr(n, c),
      unbox: x => x.0,
      box: t => GTacexpr(t),
    },
    lev,
    t,
  )
}

///|
/// [pr_glob_tactic env t]
pub fn pr_glob_tactic(env : @kernel.Env, t : GlobTacticExpr) -> @lib.Pp raise {
  pptac_pr_glob_tactic_level(env, ltop, t)
}

///|
/// [pr_atomic_tactic env sigma t] ([pr_atomic_tactic_level])
pub fn pr_atomic_tactic(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : AtomicTacticExpr,
) -> @lib.Pp raise {
  let pr : PptacPrinter[
    TTrm,
    GTrm,
    TPat,
    TPat,
    TCst,
    TRef,
    TNam,
    TOccvar,
    Unit,
    @pretyping.TLevel,
  ] = {
    pr_tactic: (_, _) => @lib.str("<tactic>"),
    pr_constr: (env, sigma, c) => @printing.pr_econstr_env(env, sigma, c),
    pr_dconstr: (env, sigma, c) => @printing.pr_glob_constr_env(env, sigma, c.0),
    pr_lconstr: (env, sigma, c) => @printing.pr_leconstr_env(env, sigma, c),
    pr_red_pattern: (env, sigma, c) => {
      @printing.pr_constr_pattern_env(env, sigma, c)
    },
    pr_lpattern: (env, sigma, c) => {
      @printing.pr_lconstr_pattern_env(env, sigma, c)
    },
    pr_constant: c => pr_evaluable_reference_env(env, c),
    pr_reference: r => @printing.pr_located(kn => pr_ltac_constant(kn), r),
    pr_name: n => @printing.pr_id(n),
    pr_occvar: o => @lib.int(o),
    // Those are not used by the atomic printer
    pr_generic: (_, _, _, _) => abort("Assert_failure: Pptactic.pr_generic"),
    pr_extend: (_, _, _) => abort("Assert_failure: Pptactic.pr_extend"),
    pr_alias: (_, _, _) => abort("Assert_failure: Pptactic.pr_alias"),
    pr_user_red: (_, _, _) => abort("Assert_failure: Pptactic.pr_user_red"),
  }
  pptac_pr_atom(
    env,
    sigma,
    pr,
    (n, c) => pptac_strip_prod_binders_constr(n, c),
    t,
  )
}

///|
/// [pr_raw_extend env sigma lev ml args]
pub fn pr_raw_extend(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lev : Int32,
  ml : MlTacticEntry,
  args : @list.List[RawTacticArg],
) -> @lib.Pp raise {
  pptac_pr_extend_rec(
    (l, t) => pr_raw_tactic_level(env, sigma, l, t),
    lev,
    ml,
    args,
  )
}

///|
/// [pr_glob_extend env lev ml args]
pub fn pr_glob_extend(
  env : @kernel.Env,
  lev : Int32,
  ml : MlTacticEntry,
  args : @list.List[GlobTacticArg],
) -> @lib.Pp raise {
  pptac_pr_extend_rec(
    (l, t) => pptac_pr_glob_tactic_level(env, l, t),
    lev,
    ml,
    args,
  )
}

///|
/// [pr_alias pr lev key args]
pub fn pr_alias(
  pr : (@pretyping.Val) -> @lib.Pp raise,
  lev : Int32,
  key : @kernel.KerName,
  args : @list.List[@pretyping.Val],
) -> @lib.Pp raise {
  pptac_pr_alias_gen((_, arg) => pr(arg), lev, key, args)
}

///|
/// [pr_extend pr lev ml args]
pub fn pr_extend(
  pr : (@pretyping.Val) -> @lib.Pp raise,
  lev : Int32,
  ml : MlTacticEntry,
  args : @list.List[@pretyping.Val],
) -> @lib.Pp raise {
  pptac_pr_extend_gen(pr, lev, ml, args)
}

///|
/// [pp_ltac_call_kind k]
pub fn pp_ltac_call_kind(k : LtacCallKind) -> @lib.Pp raise {
  match k {
    LtacNotationCall(s) => pr_alias_key(s)
    LtacNameCall(cst) => pr_ltac_constant(cst)
    // todo: don't want the KerName instead?
    LtacVarCall(_, id, _) => @lib.str(id)
    LtacAtomCall(te) =>
      pr_glob_tactic(@library.Global::env(), @lib.CAst::make(TacAtom(te)))
    LtacConstrInterp(env, sigma, c, _) =>
      @printing.pr_glob_constr_env(env, sigma, c)
    LtacMLCall(te) => pr_glob_tactic(@library.Global::env(), te)
  }
}

// Extra genarg printing rules ------------------------------------------------

///|
/// The printers given to the raw extra genarg printers: [pr_constr_expr],
/// [pr_lconstr_expr], [pr_raw_tactic_level].
let pptac_raw_prc : RawConstrPrinter = (env, sigma, c) => {
  pptac_pr_constr_expr(env, sigma, c)
}

///|
let pptac_raw_prlc : RawConstrPrinter = (env, sigma, c) => {
  pptac_pr_lconstr_expr(env, sigma, c)
}

///|
let pptac_raw_prtac : RawTacticPrinter = (env, sigma, l, t) => {
  pr_raw_tactic_level(env, sigma, l, t)
}

///|
/// The printers given to the glob extra genarg printers.
let pptac_glb_prc : GlobConstrPrinter = (env, sigma, c) => {
  pptac_pr_and_constr_expr(c => pptac_pr_glob_constr_pptac(env, sigma, c), c)
}

///|
let pptac_glb_prlc : GlobConstrPrinter = (env, sigma, c) => {
  pptac_pr_and_constr_expr(c => pptac_pr_lglob_constr_pptac(env, sigma, c), c)
}

///|
let pptac_glb_prtac : GlobTacticPrinter = (env, _sigma, l, t) => {
  pptac_pr_glob_tactic_level(env, l, t)
}

///|
/// The printers given to the top extra genarg printers: [pr_econstr_env],
/// [pr_leconstr_env], and a tactic printer printing [<tactic>].
let pptac_top_prc : ConstrPrinter = (env, sigma, c) => {
  @printing.pr_econstr_env(env, sigma, c)
}

///|
let pptac_top_prlc : ConstrPrinter = (env, sigma, c) => {
  @printing.pr_leconstr_env(env, sigma, c)
}

///|
let pptac_top_prtac : TacValuePrinter = (_env, _sigma, _, _) => {
  @lib.str("<tactic>")
}

///|
fn[A, B, C] pptac_check_extra_arg(wit : @pretyping.GenargType[A, B, C]) -> Unit {
  match wit.argument_type() {
    ExtraArgType(_) => ()
    _ =>
      abort("Can declare a pretty-printing rule only for extra argument types.")
  }
}

///|
/// [declare_extra_genarg_pprule wit raw glob top]
pub fn[A, B, C] declare_extra_genarg_pprule(
  wit : @pretyping.GenargType[A, B, C],
  raw : RawExtraGenargPrinter[A],
  glob : GlobExtraGenargPrinter[B],
  top : ExtraGenargPrinter[C],
) -> Unit {
  pptac_check_extra_arg(wit)
  let f : (A) -> @printing.PrinterResult raise = x => {
    @printing.PrinterBasic(fn(env, sigma) raise {
      raw(env)(sigma)(pptac_raw_prc)(pptac_raw_prlc)(pptac_raw_prtac)(x)
    })
  }
  let g : (B) -> @printing.PrinterResult raise = x => {
    @printing.PrinterBasic(fn(env, sigma) raise {
      glob(env)(sigma)(pptac_glb_prc)(pptac_glb_prlc)(pptac_glb_prtac)(x)
    })
  }
  let h : (C) -> @printing.TopPrinterResult raise = x => {
    @printing.TopPrinterNeedsContext(fn(env, sigma) raise {
      top(env)(sigma)(pptac_top_prc)(pptac_top_prlc)(pptac_top_prtac)(x)
    })
  }
  @printing.register_print0(wit, f, g, h)
}

///|
/// [declare_extra_genarg_pprule_with_level wit raw glob top surrounded
/// non_surrounded]
pub fn[A, B, C] declare_extra_genarg_pprule_with_level(
  wit : @pretyping.GenargType[A, B, C],
  raw : RawExtraGenargPrinterWithLevel[A],
  glob : GlobExtraGenargPrinterWithLevel[B],
  top : ExtraGenargPrinterWithLevel[C],
  surrounded : @interp.EntryRelativeLevel,
  non_surrounded : @interp.EntryRelativeLevel,
) -> Unit {
  pptac_check_extra_arg(wit)
  let f : (A) -> @printing.PrinterResult raise = x => {
    @printing.PrinterNeedsLevel({
      default_already_surrounded: surrounded,
      default_ensure_surrounded: non_surrounded,
      printer: fn(env, sigma, n) raise {
        raw(env)(sigma)(pptac_raw_prc)(pptac_raw_prlc)(pptac_raw_prtac)(n)(x)
      },
    })
  }
  let g : (B) -> @printing.PrinterResult raise = x => {
    @printing.PrinterNeedsLevel({
      default_already_surrounded: surrounded,
      default_ensure_surrounded: non_surrounded,
      printer: fn(env, sigma, n) raise {
        glob(env)(sigma)(pptac_glb_prc)(pptac_glb_prlc)(pptac_glb_prtac)(n)(x)
      },
    })
  }
  let h : (C) -> @printing.TopPrinterResult raise = x => {
    @printing.TopPrinterNeedsContextAndLevel({
      default_already_surrounded: surrounded,
      default_ensure_surrounded: non_surrounded,
      printer: fn(env, sigma, n) raise {
        top(env)(sigma)(pptac_top_prc)(pptac_top_prlc)(pptac_top_prtac)(n)(x)
      },
    })
  }
  @printing.register_print0(wit, f, g, h)
}

// Registering -----------------------------------------------------------------

///|
/// [pr_intro_pattern_env p]
fn pptac_pr_intro_pattern_env(
  p : @lib.CAst[@proofs.IntroPatternExpr[@proofs.DelayedOpenConstr]],
) -> @printing.TopPrinterResult {
  TopPrinterNeedsContext(fn(env, sigma) raise {
    let print_constr = (c : @proofs.DelayedOpenConstr) => {
      let (sigma, c) = c(env, sigma)
      @printing.pr_econstr_env(env, sigma, c)
    }
    pptac_misc_pr_intro_pattern(print_constr, p)
  })
}

///|
/// [pr_red_expr_env r]
fn pptac_pr_red_expr_env(r : @tactics.RedExpr) -> @printing.TopPrinterResult {
  TopPrinterNeedsContext(fn(env, sigma) raise {
    pr_red_expr(
      env,
      sigma,
      (
        (e, s, c) => @printing.pr_econstr_env(e, s, c),
        (e, s, c) => @printing.pr_leconstr_env(e, s, c),
        r => pr_evaluable_reference_env(env, r),
        (env, sigma, c) => {
          @printing.pr_constr_pattern_env(
            flags=@pretyping.ExternFlags::current(),
            env,
            sigma,
            c,
          )
        },
        o => @lib.int(o),
        (e, s, u) => @tactics.pr_glob_user_red_expr(e, s, u),
      ),
      r,
    )
  })
}

///|
/// [pr_bindings_env bl]
fn pptac_pr_bindings_env(
  bl : @proofs.DelayedOpen[@proofs.Bindings[@kernel.Constr]],
) -> @printing.TopPrinterResult {
  TopPrinterNeedsContext(fn(env, sigma) raise {
    let (sigma, bl) = bl(env, sigma)
    pptac_misc_pr_bindings(
      c => @printing.pr_econstr_env(env, sigma, c),
      c => @printing.pr_leconstr_env(env, sigma, c),
      bl,
    )
  })
}

///|
/// [pr_with_bindings_env bl]
fn pptac_pr_with_bindings_env(
  bl : @proofs.DelayedOpen[@proofs.WithBindings[@kernel.Constr]],
) -> @printing.TopPrinterResult {
  TopPrinterNeedsContext(fn(env, sigma) raise {
    let (sigma, bl) = bl(env, sigma)
    pptac_pr_with_bindings(
      c => @printing.pr_econstr_env(env, sigma, c),
      c => @printing.pr_leconstr_env(env, sigma, c),
      bl,
    )
  })
}

///|
/// [pr_destruction_arg_env c]
fn pptac_pr_destruction_arg_env(
  c : @tactics.DestructionArg[@proofs.DelayedOpenConstrWithBindings],
) -> @printing.TopPrinterResult {
  TopPrinterNeedsContext(fn(env, sigma) raise {
    let (sigma, c) = match c {
      (clear_flag, ElimOnConstr(g)) => {
        let (sigma, c) = g(env, sigma)
        (sigma, (clear_flag, @tactics.ElimOnConstr(c)))
      }
      (clear_flag, ElimOnAnonHyp(n)) => (sigma, (clear_flag, ElimOnAnonHyp(n)))
      (clear_flag, ElimOnIdent(id)) => (sigma, (clear_flag, ElimOnIdent(id)))
    }
    pptac_pr_destruction_arg(
      c => @printing.pr_econstr_env(env, sigma, c),
      c => @printing.pr_leconstr_env(env, sigma, c),
      c,
    )
  })
}

///|
/// [make_constr_printer f]
pub fn[A] make_constr_printer(
  f : (@kernel.Env, @engine.EvarMap, @interp.EntryRelativeLevel, A) -> @lib.Pp raise,
) -> @printing.TopPrinter[A] {
  c => {
    TopPrinterNeedsContextAndLevel({
      default_already_surrounded: @printing.ltop,
      default_ensure_surrounded: @printing.lsimpleconstr,
      printer: (env, sigma, n) => f(env, sigma, n, c),
    })
  }
}

///|
/// [lift f a]
fn[A] pptac_lift(
  f : (A) -> @lib.Pp raise,
) -> (A) -> @printing.PrinterResult raise {
  a => PrinterBasic((_env, _sigma) => f(a))
}

///|
/// [lift_env f a]
fn[A] pptac_lift_env(
  f : (@kernel.Env, @engine.EvarMap, A) -> @lib.Pp raise,
) -> (A) -> @printing.PrinterResult raise {
  a => PrinterBasic((env, sigma) => f(env, sigma, a))
}

///|
/// [lift_top f a]
fn[A] pptac_lift_top(
  f : (A) -> @lib.Pp raise,
) -> (A) -> @printing.TopPrinterResult raise {
  a => TopPrinterBasic(() => f(a))
}

///|
/// [register_basic_print0 wit f g h]
fn[R, G, T] pptac_register_basic_print0(
  wit : @pretyping.GenargType[R, G, T],
  f : (R) -> @lib.Pp raise,
  g : (G) -> @lib.Pp raise,
  h : (T) -> @lib.Pp raise,
) -> Unit {
  @printing.register_print0(
    wit,
    pptac_lift(f),
    pptac_lift(g),
    pptac_lift_top(h),
  )
}

///|
/// [pr_raw_intro_pattern]
fn pptac_pr_raw_intro_pattern(
  p : @lib.CAst[@proofs.IntroPatternExpr[@interp.ConstrExpr]],
) -> @printing.PrinterResult {
  PrinterBasic(fn(env, sigma) raise {
    pptac_misc_pr_intro_pattern(c => pptac_pr_constr_expr(env, sigma, c), p)
  })
}

///|
/// [pr_glob_intro_pattern]
fn pptac_pr_glob_intro_pattern(
  p : @lib.CAst[@proofs.IntroPatternExpr[@interp.GlobConstrAndExpr]],
) -> @printing.PrinterResult {
  PrinterBasic(fn(env, sigma) raise {
    pptac_misc_pr_intro_pattern(
      (c : @interp.GlobConstrAndExpr) => {
        pptac_pr_glob_constr_pptac(env, sigma, c.0)
      },
      p,
    )
  })
}

///|
fn pptac_glob_prc(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@interp.GlobConstrAndExpr) -> @lib.Pp raise {
  c => {
    pptac_pr_and_constr_expr(c => pptac_pr_glob_constr_pptac(env, sigma, c), c)
  }
}

///|
fn pptac_glob_prlc(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@interp.GlobConstrAndExpr) -> @lib.Pp raise {
  c => {
    pptac_pr_and_constr_expr(c => pptac_pr_lglob_constr_pptac(env, sigma, c), c)
  }
}

///|
fn init_pptactic_part2_1() -> Unit {
  let pr_bool : (Bool) -> @lib.Pp raise = b => {
    if b {
      @lib.str("true")
    } else {
      @lib.str("false")
    }
  }
  let pr_unit : (Unit) -> @lib.Pp raise = _ => @lib.str("()")
  let pr_int_or_var : (@pretyping.OrVar[Int32]) -> @lib.Pp raise = x => {
    @printing.pr_or_var(@lib.int, x)
  }
  let pr_glob_global : (@pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)]) -> @lib.Pp raise = x => {
    @printing.pr_or_var(
      y => @printing.pr_located(g => pptac_pr_global(g), y),
      x,
    )
  }
  pptac_register_basic_print0(
    @tactics.wit_int_or_var,
    pr_int_or_var,
    pr_int_or_var,
    n => @lib.int(n),
  )
  pptac_register_basic_print0(
    @tactics.wit_nat_or_var,
    pr_int_or_var,
    pr_int_or_var,
    n => @lib.int(n),
  )
  pptac_register_basic_print0(
    @tactics.wit_ref,
    q => @printing.pr_qualid(q),
    pr_glob_global,
    g => pptac_pr_global(g),
  )
  pptac_register_basic_print0(
    @tactics.wit_smart_global,
    q => @printing.pr_or_by_notation(@printing.pr_qualid, q),
    pr_glob_global,
    g => pptac_pr_global(g),
  )
  pptac_register_basic_print0(
    @tactics.wit_ident,
    id => @printing.pr_id(id),
    id => @printing.pr_id(id),
    id => @printing.pr_id(id),
  )
  pptac_register_basic_print0(
    @tactics.wit_hyp,
    id => @printing.pr_lident(id),
    id => @printing.pr_lident(id),
    id => @printing.pr_id(id),
  )
  @printing.register_print0(
    wit_intropattern,
    p => pptac_pr_raw_intro_pattern(p),
    p => pptac_pr_glob_intro_pattern(p),
    p => pptac_pr_intro_pattern_env(p),
  )
  @printing.register_print0(
    wit_simple_intropattern,
    p => pptac_pr_raw_intro_pattern(p),
    p => pptac_pr_glob_intro_pattern(p),
    p => pptac_pr_intro_pattern_env(p),
  )
  @printing.register_print0(
    @tactics.wit_clause_dft_concl,
    pptac_lift(c => pr_clauses(Some(true), x => @printing.pr_lident(x), c)),
    pptac_lift(c => pr_clauses(Some(true), x => @printing.pr_lident(x), c)),
    c => {
      TopPrinterBasic(fn() raise {
        pr_clauses(
          Some(true),
          (id : String) => @printing.pr_lident(@lib.CAst::make(id)),
          c,
        )
      })
    },
  )
  @printing.register_print0(
    @tactics.wit_constr,
    pptac_lift_env((env, sigma, c) => pptac_pr_constr_expr(env, sigma, c)),
    pptac_lift_env((env, sigma, c : @interp.GlobConstrAndExpr) => {
      pptac_pr_glob_constr_pptac(env, sigma, c.0)
    }),
    make_constr_printer((env, sigma, n, c) => {
      @printing.pr_econstr_n_env(env, sigma, n, c)
    }),
  )
  @printing.register_print0(
    @tactics.wit_uconstr,
    pptac_lift_env((env, sigma, c) => pptac_pr_constr_expr(env, sigma, c)),
    pptac_lift_env((env, sigma, c : @interp.GlobConstrAndExpr) => {
      pptac_pr_glob_constr_pptac(env, sigma, c.0)
    }),
    make_constr_printer((env, sigma, n, c) => {
      @printing.pr_closed_glob_n_env(env, sigma, n, c)
    }),
  )
  @printing.register_print0(
    @tactics.wit_open_constr,
    pptac_lift_env((env, sigma, c) => pptac_pr_constr_expr(env, sigma, c)),
    pptac_lift_env((env, sigma, c : @interp.GlobConstrAndExpr) => {
      pptac_pr_glob_constr_pptac(env, sigma, c.0)
    }),
    make_constr_printer((env, sigma, n, c) => {
      @printing.pr_econstr_n_env(env, sigma, n, c)
    }),
  )
  @printing.register_print0(
    @tactics.wit_red_expr,
    pptac_lift_env((env, sigma, r) => {
      pr_red_expr(
        env,
        sigma,
        (
          (env, sigma, c) => pptac_pr_constr_expr(env, sigma, c),
          (env, sigma, c) => pptac_pr_lconstr_expr(env, sigma, c),
          c => @printing.pr_or_by_notation(@printing.pr_qualid, c),
          (env, sigma, c) => pptac_pr_constr_pattern_expr(env, sigma, c),
          x => pr_int_or_var(x),
          (env, sigma, u) => @tactics.pr_raw_user_red_expr(env, sigma, u),
        ),
        r,
      )
    }),
    pptac_lift_env((env, sigma, r) => {
      pr_red_expr(
        env,
        sigma,
        (
          (env, sigma, c) => pptac_glob_prc(env, sigma)(c),
          (env, sigma, c) => pptac_glob_prlc(env, sigma)(c),
          c => {
            @printing.pr_or_var(
              x => pr_and_short_name(r => pptac_pr_evaluable_reference(r), x),
              c,
            )
          },
          (env, sigma, c) => pptac_glob_prc(env, sigma)(c),
          x => pr_int_or_var(x),
          (env, sigma, u) => @tactics.pr_glob_user_red_expr(env, sigma, u),
        ),
        r,
      )
    }),
    r => pptac_pr_red_expr_env(r),
  )
  pptac_register_basic_print0(
    wit_quant_hyp,
    h => pr_quantified_hypothesis(h),
    h => pr_quantified_hypothesis(h),
    h => pr_quantified_hypothesis(h),
  )
  @printing.register_print0(
    wit_bindings,
    pptac_lift_env((env, sigma, bl) => {
      pptac_misc_pr_bindings_no_with(
        c => pptac_pr_constr_expr(env, sigma, c),
        c => pptac_pr_lconstr_expr(env, sigma, c),
        bl,
      )
    }),
    pptac_lift_env((env, sigma, bl) => {
      pptac_misc_pr_bindings_no_with(
        pptac_glob_prc(env, sigma),
        pptac_glob_prlc(env, sigma),
        bl,
      )
    }),
    bl => pptac_pr_bindings_env(bl),
  )
  @printing.register_print0(
    wit_constr_with_bindings,
    pptac_lift_env((env, sigma, cb) => {
      pptac_pr_with_bindings(
        c => pptac_pr_constr_expr(env, sigma, c),
        c => pptac_pr_lconstr_expr(env, sigma, c),
        cb,
      )
    }),
    pptac_lift_env((env, sigma, cb) => {
      pptac_pr_with_bindings(
        pptac_glob_prc(env, sigma),
        pptac_glob_prlc(env, sigma),
        cb,
      )
    }),
    bl => pptac_pr_with_bindings_env(bl),
  )
  @printing.register_print0(
    wit_open_constr_with_bindings,
    pptac_lift_env((env, sigma, cb) => {
      pptac_pr_with_bindings(
        c => pptac_pr_constr_expr(env, sigma, c),
        c => pptac_pr_lconstr_expr(env, sigma, c),
        cb,
      )
    }),
    pptac_lift_env((env, sigma, cb) => {
      pptac_pr_with_bindings(
        pptac_glob_prc(env, sigma),
        pptac_glob_prlc(env, sigma),
        cb,
      )
    }),
    bl => pptac_pr_with_bindings_env(bl),
  )
  @printing.register_print0(
    wit_destruction_arg,
    pptac_lift_env((env, sigma, d) => {
      pptac_pr_destruction_arg(
        c => pptac_pr_constr_expr(env, sigma, c),
        c => pptac_pr_lconstr_expr(env, sigma, c),
        d,
      )
    }),
    pptac_lift_env((env, sigma, d) => {
      pptac_pr_destruction_arg(
        pptac_glob_prc(env, sigma),
        pptac_glob_prlc(env, sigma),
        d,
      )
    }),
    d => pptac_pr_destruction_arg_env(d),
  )
  pptac_register_basic_print0(
    @tactics.wit_int,
    n => @lib.int(n),
    n => @lib.int(n),
    n => @lib.int(n),
  )
  pptac_register_basic_print0(@tactics.wit_bool, pr_bool, pr_bool, pr_bool)
  pptac_register_basic_print0(@tactics.wit_unit, pr_unit, pr_unit, pr_unit)
  pptac_register_basic_print0(
    @tactics.wit_pre_ident,
    s => @lib.str(s),
    s => @lib.str(s),
    s => @lib.str(s),
  )
  pptac_register_basic_print0(
    @tactics.wit_string,
    s => @lib.qstring(s),
    s => @lib.qstring(s),
    s => @lib.qstring(s),
  )
}

///|
/// [Pptactic.Internal.pr_tacvalue_ref]
pub let pptactic_pr_tacvalue_ref : Ref[(@kernel.Env, TacValue) -> @lib.Pp raise] = Ref((
    _,
    _,
  ) => abort("Assert_failure: Pptactic.pr_tacvalue_ref"),
)

///|
/// [pr_tacvalue env v]
pub fn pr_tacvalue(env : @kernel.Env, v : TacValue) -> @lib.Pp raise {
  (pptactic_pr_tacvalue_ref.val)(env, v)
}

///|
fn init_pptactic_part2_2() -> Unit {
  let printer : RawExtraGenargPrinterWithLevel[RawTacticExpr] = env => {
    sigma => _ => _ => prtac => n => x => prtac(env, sigma, n, x)
  }
  let gprinter : GlobExtraGenargPrinterWithLevel[GlobTacticExpr] = env => {
    sigma => _ => _ => prtac => n => x => prtac(env, sigma, n, x)
  }
  let top_print : ExtraGenargPrinterWithLevel[TacValue] = env => {
    _ => _ => _ => _ => _ => v => pr_tacvalue(env, v)
  }
  declare_extra_genarg_pprule_with_level(
    wit_tactic,
    printer,
    gprinter,
    top_print,
    ltop,
    LevelLe(0),
  )
}

///|
fn init_pptactic_part2_3() -> Unit {
  let pr_glob_tac_in_term = (
    env : @kernel.Env,
    _sigma : @engine.EvarMap,
    l : @interp.EntryRelativeLevel,
    x : (@sorted_set.SortedSet[String], GlobTacticExpr),
  ) => {
    let (used_ntnvars, tac) = x
    let ppids = {
      let ids = @kernel.id_set_elements(used_ntnvars)
      if ids.is_empty() {
        @lib.mt()
      } else {
        @lib.hov(
          0,
          @lib.pr_sequence(@lib.str, @list.List(ids)) + @lib.str(" |-"),
        ) +
        @lib.spc()
      }
    }
    let p = pptac_pr_glob_tactic_level(env, l, tac)
    @lib.hov(2, ppids + p)
  }
  @printing.register_constr_print(
    wit_ltac_in_term,
    x => {
      PrinterNeedsLevel({
        default_already_surrounded: ltop,
        default_ensure_surrounded: LevelLe(0),
        printer: (env, sigma, n) => pr_raw_tactic_level(env, sigma, n, x),
      })
    },
    x => {
      PrinterNeedsLevel({
        default_already_surrounded: ltop,
        default_ensure_surrounded: LevelLe(0),
        printer: (env, sigma, n) => pr_glob_tac_in_term(env, sigma, n, x),
      })
    },
  )
}

///|
fn init_pptactic_part2_4() -> Unit {
  @tactics.Gentactic::register_print(
    wit_ltac,
    x => {
      PrinterNeedsLevel({
        default_already_surrounded: ltop,
        default_ensure_surrounded: LevelLe(0),
        printer: (env, sigma, n) => pr_raw_tactic_level(env, sigma, n, x),
      })
    },
    x => {
      PrinterNeedsLevel({
        default_already_surrounded: ltop,
        default_ensure_surrounded: LevelLe(0),
        printer: (env, _sigma, n) => pptac_pr_glob_tactic_level(env, n, x),
      })
    },
  )
}
