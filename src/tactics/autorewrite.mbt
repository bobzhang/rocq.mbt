// Port of tactics/autorewrite.ml: the rewriting-rule databases
// ([Hint Rewrite]) and the [autorewrite] tactic.
//
// Deviations:
// * [Autorewrite.RewRule.t] is the struct [RewRule] (OCaml's [rew_rule],
//   whose fields keep their OCaml names); the accessors of the [RewRule]
//   module are the methods [RewRule::rew_lemma] (the pair
//   [(rew_ctx, rew_lemma)]), [RewRule::rew_l2r] and [RewRule::rew_tac].
//   [HintIdent.compare] ([KerName.compare] of the ids) is the [Compare]
//   instance of [RewRule].
// * [DTerm.t] is the private enum [ArwDTerm] (with the OCaml constructor
//   names); its [Compare] is [DTerm.compare] (including the quirk that two
//   [DArray]s compare as 1). [Id.compare] of the inductive labels is
//   [@clib.CString::compare].
// * The module [HintDN] (over [Dn.Make(PTerm)(Ident)]) is the private type
//   [ArwHintDn] = [Dn[ArwDTerm, RewRule]] with the private functions
//   [arw_hintdn_add], [arw_search_pattern], [arw_find_all].
//   [Environ.QConstant/QInd/QConstruct.canonize] are the identity (names are
//   canonical, see PORTING.md).
// * [exception CannotFilter] is the private suberror [ArwCannotFilter];
//   [align_prod_letin]'s [invalid_arg] (caught by its only caller) is an
//   [Option]. [Pt.Meta] in [pat_of_constr] ([assert false]) aborts.
// * [find_base]'s [Not_found] (of [String.Map.find]) is an [Option]
//   ([arw_raw_find_base]). The summary [rewtab] is a [SortedMap] keyed by
//   [String] (only looked up, never iterated). [List.sort] is a stable sort.
// * [Exninfo.reify] / [~info] of [tclZEROMSG] are dropped.
// * Non-raising closure: [subst_hintrewrite] is a Libobject
//   [subst_function], which cannot raise; the [Not_found] that
//   [Gentactic.subst] raises for an unregistered generic tactic (OCaml
//   propagates it) aborts there.
// * [one_base], [autorewrite], [gen_auto_multi_rewrite],
//   [auto_multi_rewrite], [auto_multi_rewrite_with] raise: as in OCaml,
//   [find_rewrites] raises the "Rewriting base ... does not exist." user
//   error while the tactic is being built (and [Proofview.wrap_exceptions]
//   re-raises critical errors).
// * [subst_hintrewrite] / [List.Smart.map] always rebuild the hints (sharing
//   is not observable); as upstream, the substituted [rew_id] is computed
//   but NOT stored in the new hint.
// * [HintDN.search_pattern] reproduces an upstream quirk: its
//   [List.fold_left] has the accumulator and the list swapped, so it
//   returns the candidates of the discrimination net without running
//   [filtering] on them.
// * [warn_implicit_create_hint_db]'s category [Deprecation.Version.v9_2] is
//   [@lib.Deprecation::get_generic_cat("9.2")].

///|
/// [rew_rule] ([Autorewrite.RewRule.t])
pub struct RewRule {
  rew_id : @kernel.KerName
  rew_lemma : @kernel.Constr
  rew_type : @kernel.Constr
  rew_pat : @kernel.Constr
  rew_ctx : @engine.SortContextSet
  rew_vars : @sorted_set.SortedSet[String]
  rew_l2r : Bool
  rew_tac : GlobGenericTactic?
}

///|
/// [RewRule.rew_lemma]
pub fn RewRule::rew_lemma(
  self : RewRule,
) -> (@engine.SortContextSet, @kernel.Constr) {
  (self.rew_ctx, self.rew_lemma)
}

///|
/// [RewRule.rew_l2r]
pub fn RewRule::rew_l2r(self : RewRule) -> Bool {
  self.rew_l2r
}

///|
/// [RewRule.rew_tac]
pub fn RewRule::rew_tac(self : RewRule) -> GlobGenericTactic? {
  self.rew_tac
}

///|
/// [HintIdent.compare]
impl Compare for RewRule with compare(r1, r2) {
  @kernel.KerName::raw_compare(r1.rew_id, r2.rew_id)
}

///|
impl Eq for RewRule with equal(r1, r2) {
  @kernel.KerName::raw_compare(r1.rew_id, r2.rew_id) == 0
}

// Representation/approximation of terms to use in the dnet:
//
// - no meta or evar (use ['a pattern] for that)
//
// - [Rel]s and [Sort]s are not taken into account (that's why we need
//   a second pass of linear filterin on the results - it's not a perfect
//   term indexing structure)

///|
/// [unit DTerm.t]
priv enum ArwDTerm {
  DRel
  DSort
  DRef(@kernel.GlobRef)
  DProd
  DLet
  DLambda
  DApp
  DCase(@kernel.CaseInfo)
  DFix(Array[Int], Int)
  DCoFix(Int)
  DInt(Int64)
  DFloat(Double)
  DString(Bytes)
  DArray
}

///|
/// [DTerm.compare_ci]
fn arw_compare_ci(ci1 : @kernel.CaseInfo, ci2 : @kernel.CaseInfo) -> Int {
  let c = @clib.CString::compare(ci1.ind.mind.label, ci2.ind.mind.label)
  if c == 0 {
    let c = ci1.npar.compare(ci2.npar)
    if c == 0 {
      let c = @clib.CArray::compare(
        (x : Int, y : Int) => x.compare(y),
        ci1.cstr_ndecls,
        ci2.cstr_ndecls,
      )
      if c == 0 {
        @clib.CArray::compare(
          (x : Int, y : Int) => x.compare(y),
          ci1.cstr_nargs,
          ci2.cstr_nargs,
        )
      } else {
        c
      }
    } else {
      c
    }
  } else {
    c
  }
}

///|
/// [DTerm.compare]
fn arw_dterm_compare(t1 : ArwDTerm, t2 : ArwDTerm) -> Int {
  match (t1, t2) {
    (DRel, DRel) => 0
    (DRel, _) => -1
    (_, DRel) => 1
    (DSort, DSort) => 0
    (DSort, _) => -1
    (_, DSort) => 1
    (DRef(gr1), DRef(gr2)) => @kernel.GlobRef::raw_compare(gr1, gr2)
    (DRef(_), _) => -1
    (_, DRef(_)) => 1
    (DProd, DProd) => 0
    (DProd, _) => -1
    (_, DProd) => 1
    (DLet, DLet) => 0
    (DLet, _) => -1
    (_, DLet) => 1
    (DLambda, DLambda) | (DApp, DApp) => 0
    (DLambda, _) => -1
    (_, DLambda) => 1
    (DApp, _) => -1
    (_, DApp) => 1
    (DCase(ci1), DCase(ci2)) => arw_compare_ci(ci1, ci2)
    (DCase(_), _) => -1
    (_, DCase(_)) => 1
    (DFix(i1, j1), DFix(i2, j2)) => {
      let c = j1.compare(j2)
      if c == 0 {
        @clib.CArray::compare((x : Int, y : Int) => x.compare(y), i1, i2)
      } else {
        c
      }
    }
    (DFix(_), _) => -1
    (_, DFix(_)) => 1
    (DCoFix(i1), DCoFix(i2)) => i1.compare(i2)
    (DCoFix(_), _) => -1
    (_, DCoFix(_)) => 1
    (DInt(i1), DInt(i2)) => @kernel.uint63_compare(i1, i2)
    (DInt(_), _) => -1
    (_, DInt(_)) => 1
    (DFloat(f1), DFloat(f2)) => @kernel.float64_total_compare(f1, f2)
    (DFloat(_), _) => -1
    (_, DFloat(_)) => 1
    (DString(s1), DString(s2)) => @kernel.pstring_compare(s1, s2)
    (DString(_), _) => -1
    (_, DString(_)) => 1
    (DArray, DArray) => 1
  }
}

///|
impl Compare for ArwDTerm with compare(t1, t2) {
  arw_dterm_compare(t1, t2)
}

///|
impl Eq for ArwDTerm with equal(t1, t2) {
  arw_dterm_compare(t1, t2) == 0
}

// Terms discrimination nets
// Uses the general dnet datatype on DTerm.t
// (here you can restart reading)

///|
/// [HintDN.t]
type ArwHintDn = Dn[ArwDTerm, RewRule]

///|
/// [HintDN.pat_of_constr env c]
fn arw_pat_of_constr(
  env : @kernel.Env,
  c : @kernel.Constr,
) -> (ArwDTerm, @list.List[@kernel.Constr])? {
  match c {
    Rel(_) => Some((DRel, @list.List([])))
    Sort(_) => Some((DSort, @list.List([])))
    Var(i) => Some((DRef(VarRef(i)), @list.List([])))
    Const(c, _) => Some((DRef(ConstRef(c)), @list.List([])))
    Ind(i, _) => Some((DRef(IndRef(i)), @list.List([])))
    Construct(c, _) => Some((DRef(ConstructRef(c)), @list.List([])))
    Meta(_) => abort("Assert_failure: Autorewrite.HintDN.pat_of_constr")
    Evar(_, _) => None
    Case(ci, _, _, c1, _, c2, ca) => {
      let args = [c1.body, c2]
      for b in ca {
        args.push(b.body)
      }
      Some((DCase(ci), @list.List(args)))
    }
    Fix(fx) => {
      let args = fx.decl.types.copy()
      args.append(fx.decl.bodies)
      Some((DFix(fx.recindxs, fx.index), @list.List(args)))
    }
    CoFix(cfx) => {
      let args = cfx.decl.types.copy()
      args.append(cfx.decl.bodies)
      Some((DCoFix(cfx.index), @list.List(args)))
    }
    Cast(c, _, _) => arw_pat_of_constr(env, c)
    Lambda(_, t, c) => Some((DLambda, @list.List([t, c])))
    Prod(_, t, u) => Some((DProd, @list.List([t, u])))
    LetIn(_, c, t, u) => Some((DLet, @list.List([c, t, u])))
    App(f, ca) => {
      let len = ca.length()
      let a = ca[len - 1]
      let ca = ca[0:len - 1].to_owned()
      Some((DApp, @list.List([@kernel.mk_app(f, ca), a])))
    }
    Proj(p, _, c) =>
      // UnsafeMonomorphic is fine because the term will only be used
      // by pat_of_constr which ignores universes
      arw_pat_of_constr(
        env,
        @kernel.mk_app(
          @kernel.mk_const(env.projection_repr_constant(p.repr)),
          [c],
        ),
      )
    Int(i) => Some((DInt(i), @list.List([])))
    Float(f) => Some((DFloat(f), @list.List([])))
    String(s) => Some((DString(s), @list.List([])))
    Array(_, t, def, ty) => {
      let args = t.copy()
      args.push(def)
      args.push(ty)
      Some((DArray, @list.List(args)))
    }
  }
}

///|
/// [HintDN.add env c id dn]
fn arw_hintdn_add(
  env : @kernel.Env,
  c : @kernel.Constr,
  id : RewRule,
  dn : ArwHintDn,
) -> ArwHintDn {
  // We used to consider the types of the product as well, but since the dnet
  // is only computing an approximation rectified by [filtering] we do not
  // anymore.
  let (_, c) = @kernel.decompose_prod_decls(c)
  let c = Dn::pattern(c => arw_pat_of_constr(env, c), c)
  dn.add(c, id)
}

///|
/// [split_app sigma c]:
/// App(c,[t1,...tn]) -> ([c,t1,...,tn-1],tn)
/// App(c,[||]) -> ([],c)
fn arw_split_app(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@list.List[@kernel.Constr], @kernel.Constr) {
  match @engine.kind(sigma, c) {
    App(c, l) => {
      let len = l.length()
      if len == 0 {
        (@list.List([]), c)
      } else {
        let last = l[len - 1]
        let prev = [c]
        for i in 0..<(len - 1) {
          prev.push(l[i])
        }
        (@list.List(prev), last)
      }
    }
    _ => abort("Assert_failure: Autorewrite.split_app")
  }
}

///|
/// [exception CannotFilter]
priv suberror ArwCannotFilter

///|
/// [filtering env sigma ctx cv_pb c1 c2]
fn arw_filtering(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : Int,
  cv_pb : @kernel.ConvPb,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> Bool {
  let evm : Ref[@sorted_map.SortedMap[Int, (Int, @kernel.Constr)]] = Ref(
    @sorted_map.SortedMap::empty(),
  )
  let define_ = (
    cv_pb : @kernel.ConvPb,
    e1 : Int,
    ev : Int,
    c1 : @kernel.Constr,
  ) => {
    match evm.val.get(ev) {
      Some((e2, c2)) => {
        let shift = e1 - e2
        if @engine.constr_cmp(env, sigma, cv_pb, c1, @kernel.lift(shift, c2)) {
          ()
        } else {
          raise ArwCannotFilter
        }
      }
      None => evm.val = evm.val.insert(ev, (e1, c1))
    }
  }
  fn aux(
    ctx : Int,
    cv_pb : @kernel.ConvPb,
    c1 : @kernel.Constr,
    c2 : @kernel.Constr,
  ) -> Unit raise ArwCannotFilter {
    match (@engine.kind(sigma, c1), @engine.kind(sigma, c2)) {
      (App(_), App(_)) => {
        let (p1, l1) = arw_split_app(sigma, c1)
        let (p2, l2) = arw_split_app(sigma, c2)
        aux(ctx, cv_pb, l1, l2)
        match (p1, p2) {
          (Empty, Empty) => ()
          (More(h1, tail=p1), More(h2, tail=p2)) =>
            aux(
              ctx,
              cv_pb,
              @engine.applist(h1, p1),
              @engine.applist(h2, p2),
            )
          _ => abort("Assert_failure: Autorewrite.filtering")
        }
      }
      (Prod(_, t1, c1), Prod(_, t2, c2)) => {
        aux(ctx, cv_pb, t1, t2)
        aux(ctx + 1, cv_pb, c1, c2)
      }
      (_, Evar(ev, _)) => define_(cv_pb, ctx, ev, c1)
      (Evar(ev, _), _) => define_(cv_pb, ctx, ev, c2)
      _ => {
        let f : (@kernel.ConvPb, @kernel.Constr, @kernel.Constr) -> Bool raise ArwCannotFilter = (
          pb,
          c1,
          c2,
        ) => {
          aux(ctx, pb, c1, c2)
          true
        }
        if @engine.compare_constr_univ(env, sigma, f, cv_pb, c1, c2) {
          ()
        } else {
          raise ArwCannotFilter
        }
        // TODO: le reste des binders
      }
    }
  }

  aux(ctx, cv_pb, c1, c2) catch {
    ArwCannotFilter => return false
  }
  true
}

///|
/// [align_prod_letin sigma c a]; [None] for OCaml's [invalid_arg].
fn arw_align_prod_letin(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  a : @kernel.Constr,
) -> (Int, @kernel.Constr)? {
  let (lc, _) = @engine.decompose_prod_decls_e(sigma, c)
  let (l, a) = @engine.decompose_prod_decls_e(sigma, a)
  let lc = lc.length()
  let n = l.length()
  if n < lc {
    return None
  }
  let l1 = l.firstn(lc)
  Some((n - lc, @engine.it_mk_prod_or_letin_e(a, l1)))
}

///|
/// [HintDN.decomp env pat]
fn arw_decomp(
  env : @kernel.Env,
  pat : @kernel.Constr,
) -> DnLookupRes[(ArwDTerm, @list.List[@kernel.Constr])] {
  match arw_pat_of_constr(env, pat) {
    None => Everything
    Some((lbl, args)) => Label((lbl, args))
  }
}

///|
/// [HintDN.search_pattern env dn cpat]: all terms/patterns in [dn]
/// matching/matched by [cpat].
fn arw_search_pattern(
  env : @kernel.Env,
  dn : ArwHintDn,
  cpat : @kernel.Constr,
) -> @list.List[RewRule] {
  let (_dctx, dpat) = @kernel.decompose_prod_decls(cpat)
  let whole_c = cpat
  // Upstream's [List.fold_left f (TDnet.lookup ...) []] swaps the initial
  // accumulator and the list: the fold runs over the empty list and returns
  // the lookup result unfiltered. This is reproduced literally.
  let mut acc : @list.List[RewRule] = dn.lookup(c => arw_decomp(env, c), dpat)
  let ids : @list.List[RewRule] = @list.List([])
  for id in ids {
    let c_id = id.rew_pat
    let (ctx, wc) = match
      arw_align_prod_letin(@engine.EvarMap::empty(), whole_c, c_id) {
      // FIXME
      Some(r) => r
      None => (0, c_id)
    }
    if arw_filtering(env, @engine.EvarMap::empty(), ctx, CUMUL, whole_c, wc) {
      acc = acc.prepend(id)
    }
  }
  acc
}

///|
/// [HintDN.find_all dn]: all idents contained in [dn].
fn arw_find_all(dn : ArwHintDn) -> @list.List[RewRule] {
  dn.lookup((_ : Unit) => Everything, ())
}

///|
/// [rewrite_db]
priv struct ArwRewriteDb {
  rdb_hintdn : ArwHintDn
  rdb_order : @sorted_map.SortedMap[@kernel.KerName, Int]
  rdb_maxuid : Int
}

///|
/// [empty_rewrite_db]
fn arw_empty_rewrite_db() -> ArwRewriteDb {
  {
    rdb_hintdn: Dn::empty(),
    rdb_order: @sorted_map.SortedMap::empty(),
    rdb_maxuid: 0,
  }
}

// Summary and Object declaration

///|
/// [rewtab]
let arw_rewtab : Ref[@sorted_map.SortedMap[String, ArwRewriteDb]] = @library.Summary::ref_(
  name="autorewrite",
  @sorted_map.SortedMap::empty(),
)

///|
/// [raw_find_base bas]; [None] for [Not_found].
fn arw_raw_find_base(bas : String) -> ArwRewriteDb? {
  arw_rewtab.val.get(bas)
}

///|
/// [find_base bas]
fn arw_find_base(bas : String) -> ArwRewriteDb raise {
  match arw_raw_find_base(bas) {
    Some(db) => db
    None =>
      @lib.user_err(
        @lib.str("Rewriting base ") + @lib.str(bas) + @lib.str(" does not exist."),
      )
  }
}

///|
/// [List.sort] (stable) of rules by decreasing insertion order in [db].
fn arw_sort_rules(
  db : ArwRewriteDb,
  l : @list.List[RewRule],
) -> @list.List[RewRule] {
  let find = (r : RewRule) => match db.rdb_order.get(r.rew_id) {
    Some(i) => i
    None => abort("Not_found: Autorewrite.find_rewrites")
  }
  let arr = l.to_array()
  arr.mut_view().stable_sort_by((r1, r2) => find(r2).compare(find(r1)))
  @list.List(arr)
}

///|
/// [find_rewrites bas]: the rules of the base [bas], most recent first.
pub fn find_rewrites(bas : String) -> @list.List[RewRule] raise {
  let db = arw_find_base(bas)
  arw_sort_rules(db, arw_find_all(db.rdb_hintdn))
}

///|
/// [find_matches env bas pat]: the rules of the base [bas] whose pattern
/// matches [pat], most recent first.
pub fn find_matches(
  env : @kernel.Env,
  bas : String,
  pat : @kernel.Constr,
) -> @list.List[RewRule] raise {
  let base = arw_find_base(bas)
  let res = arw_search_pattern(env, base.rdb_hintdn, pat)
  arw_sort_rules(base, res)
}

///|
/// [print_rewrite_hintdb bas]
pub fn print_rewrite_hintdb(bas : String) -> @lib.Pp raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let rules = find_rewrites(bas)
  let docs : Array[@lib.Pp] = []
  for h in rules {
    // [++] evaluates its right operand first
    let tac = match h.rew_tac {
      Some(tac) =>
        @lib.str(" then use tactic ") + Gentactic::print_glob(env, sigma, tac)
      None => @lib.mt()
    }
    let ty = @printing.pr_lconstr_env(env, sigma, h.rew_type)
    let lem = @printing.pr_lconstr_env(env, sigma, h.rew_lemma)
    docs.push(
      @lib.str(if h.rew_l2r { "rewrite -> " } else { "rewrite <- " }) +
      lem +
      @lib.str(" of type ") +
      ty +
      tac,
    )
  }
  @lib.str("Database ") +
  @lib.str(bas) +
  @lib.fnl() +
  @lib.prlist_with_sep(@lib.fnl, x => x, @list.List(docs))
}

///|
/// [tclMAP_rev f args]
fn[A] arw_tcl_map_rev(
  f : (A) -> @engine.Tactic[Unit] raise?,
  args : @list.List[A],
) -> @engine.Tactic[Unit] raise? {
  let mut accu = @engine.tcl_unit(())
  for arg in args {
    accu = tcl_then(accu, f(arg))
  }
  accu
}

///|
/// [one_base where conds tac_main bas forward]: applies all the rules of
/// one base.
fn arw_one_base(
  where_ : String?,
  conds : Conditions,
  tac_main : @engine.Tactic[Unit],
  bas : String,
  forward : Bool,
) -> @engine.Tactic[Unit] raise {
  let lrul = find_rewrites(bas)
  let rewrite = (dir : Bool, c : @kernel.Constr, tac : @engine.Tactic[Unit]) => {
    let c = (c, @proofs.NoBindings)
    general_rewrite(
      where_~,
      l2r=dir,
      AllOccurrences,
      freeze=true,
      dep=false,
      with_evars=false,
      tac=(tac, conds),
      c,
    )
  }
  let try_rewrite = (h : RewRule, tc : @engine.Tactic[Unit]) => @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    if !h.rew_vars.is_subset(env.section_variables()) {
      tcl_fail(@lib.str("Rewrite hint refers to unavailable variables."))
    } else {
      let (sigma, subst) = sigma.fresh_sort_context_instance(h.rew_ctx)
      let c_ = @kernel.subst_univs_level_constr(subst, h.rew_lemma)
      @engine.tcl_then(
        @engine.PvUnsafe::tcl_evars(sigma),
        rewrite(h.rew_l2r == forward, c_, tc),
      )
    }
  })
  @engine.tcl_bind(@engine.tcl_proof_info(), _ => {
    let eval = (h : RewRule) => {
      let tac = match h.rew_tac {
        None => @engine.tcl_unit(())
        Some(tac) => Gentactic::interp(tac)
      }
      tcl_repeat_main(tcl_thenfirst(try_rewrite(h, tac), tac_main))
    }
    let lrul = arw_tcl_map_rev(eval, lrul)
    tcl_repeat_main(@engine.tcl_progress(lrul))
  })
}

///|
/// [autorewrite ?conds ?forward tac_main lbas]: the AutoRewrite tactic. The
/// optional conditions tell rewrite how to handle matching and
/// side-condition solving. Default is [Naive]: first match in the clause,
/// don't look at the side-conditions to tell if the rewrite succeeded.
pub fn autorewrite(
  conds? : Conditions = Naive,
  forward? : Bool = true,
  tac_main : @engine.Tactic[Unit],
  lbas : @list.List[String],
) -> @engine.Tactic[Unit] raise {
  tcl_repeat_main(
    @engine.tcl_progress(
      arw_tcl_map_rev(
        bas => arw_one_base(None, conds, tac_main, bas, forward),
        lbas,
      ),
    ),
  )
}

///|
/// [autorewrite_multi_in ?conds ?forward idl tac_main lbas]
fn arw_autorewrite_multi_in(
  conds : Conditions,
  forward : Bool,
  idl : @list.List[String],
  tac_main : @engine.Tactic[Unit],
  lbas : @list.List[String],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    // let's check at once if id exists (to raise the appropriate error)
    for id in idl {
      ignore(@proofs.pf_get_hyp(id, gl))
    }
    tcl_map(
      id => tcl_repeat_main(
        @engine.tcl_progress(
          arw_tcl_map_rev(
            bas => arw_one_base(Some(id), conds, tac_main, bas, forward),
            lbas,
          ),
        ),
      ),
      idl,
    )
  })
}

///|
/// [autorewrite_in ?conds ?forward id tac_main lbas]
pub fn autorewrite_in(
  conds? : Conditions = Naive,
  forward? : Bool = true,
  id : String,
  tac_main : @engine.Tactic[Unit],
  lbas : @list.List[String],
) -> @engine.Tactic[Unit] {
  arw_autorewrite_multi_in(
    conds,
    forward,
    @list.List::singleton(id),
    tac_main,
    lbas,
  )
}

///|
/// [gen_auto_multi_rewrite conds tac_main lbas forward cl]
fn arw_gen_auto_multi_rewrite(
  conds : Conditions,
  tac_main : @engine.Tactic[Unit],
  lbas : @list.List[String],
  forward : Bool,
  cl : @pretyping.Clause,
) -> @engine.Tactic[Unit] raise {
  let try_do_hyps = (l : @list.List[String]) => arw_autorewrite_multi_in(
    conds,
    forward,
    l,
    tac_main,
    lbas,
  )
  let concl_tac = if !(cl.concl_occs is NoOccurrences) {
    autorewrite(conds~, forward~, tac_main, lbas)
  } else {
    @engine.tcl_unit(())
  }
  if !@pretyping.is_all_occurrences(cl.concl_occs) &&
    !(cl.concl_occs is NoOccurrences) {
    tcl_zeromsg(
      @lib.str(
        "The \"at\" syntax isn't available yet for the autorewrite tactic.",
      ),
    )
  } else {
    match cl.onhyps {
      Some(Empty) => concl_tac
      Some(l) => tcl_thenfirst(concl_tac, try_do_hyps(l.map(h => h.0.1)))
      None => {
        let hyp_tac =
          // try to rewrite in all hypothesis (except maybe the rewritten one)
          @engine.Goal::enter(gl => {
            let ids = @proofs.pf_ids_of_hyps(gl)
            try_do_hyps(ids)
          })
        tcl_thenfirst(concl_tac, hyp_tac)
      }
    }
  }
}

///|
/// [auto_multi_rewrite ?conds ?forward lems cl]
pub fn auto_multi_rewrite(
  conds? : Conditions = Naive,
  forward? : Bool = true,
  lems : @list.List[String],
  cl : @pretyping.Clause,
) -> @engine.Tactic[Unit] raise {
  @engine.wrap_exceptions(() => arw_gen_auto_multi_rewrite(
    conds,
    @engine.tcl_unit(()),
    lems,
    forward,
    cl,
  ))
}

///|
/// [fresh_key]'s counter: same hack as auto hints, we generate an
/// essentially unique identifier for rewrite hints.
let arw_fresh_key_counter : Ref[Int] = @library.Summary::ref_(
  name="REWHINT-COUNTER",
  0,
)

///|
/// [fresh_key ()]
fn arw_fresh_key() -> @kernel.KerName {
  arw_fresh_key_counter.val = arw_fresh_key_counter.val + 1
  let cur = arw_fresh_key_counter.val
  let lbl = "_" + cur.to_string()
  let kn = @library.Lib::make_kn(lbl)
  let mp = kn.modpath
  // We embed the full path of the kernel name in the label so that the
  // identifier should be unique. This ensures that including two modules
  // together won't confuse the corresponding labels.
  let lbl = mp.to_string() + "#" + cur.to_string()
  @kernel.KerName::make(mp, lbl)
}

///|
/// [auto_multi_rewrite_with ?conds ?forward tac_main lbas cl]
pub fn auto_multi_rewrite_with(
  conds? : Conditions = Naive,
  forward? : Bool = true,
  tac_main : @engine.Tactic[Unit],
  lbas : @list.List[String],
  cl : @pretyping.Clause,
) -> @engine.Tactic[Unit] raise {
  let onconcl = match cl.concl_occs {
    NoOccurrences => false
    _ => true
  }
  match (onconcl, cl.onhyps) {
    (false, Some(More(_, tail=Empty))) | (true, Some(Empty)) | (false, Some(Empty)) =>
      // autorewrite with .... in clause using tac n'est sur que
      // si clause represente soit le but soit UNE hypothese
      @engine.wrap_exceptions(() => arw_gen_auto_multi_rewrite(
        conds, tac_main, lbas, forward, cl,
      ))
    _ =>
      tcl_zeromsg(
        @lib.strbrk(
          "autorewrite .. in .. using can only be used either with a unique hypothesis or on the conclusion.",
        ),
      )
  }
}

///|
/// [db_obj]
priv struct ArwDbObj {
  db_local : Bool
  db_name : String
}

///|
/// [warn_create_hintdb]
let arw_warn_create_hintdb : @lib.WarnMsg[ArwDbObj] = @lib.CWarnings::create(
  name="already-declared-rewrite-hint-db",
  category=@lib.CoreCategories::automation(),
  db => @lib.str("Rewrite hint database ") +
  @lib.str(db.db_name) +
  @lib.str(" already exists."),
)

///|
/// [warn_implicit_create_hint_db]
let arw_warn_implicit_create_hint_db : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="implicit-create-rewrite-hint-db",
  category=@lib.Deprecation::get_generic_cat("9.2"),
  db => @lib.strbrk(
    "Implicitly declaring Rewrite hint databases is deprecated. Please explicitly create ",
  ) +
  @lib.quote(@lib.str(db)),
)

///|
/// [cache_db db]
fn arw_cache_db(db : ArwDbObj) -> Unit raise {
  match arw_rewtab.val.get(db.db_name) {
    None =>
      arw_rewtab.val = arw_rewtab.val.insert(
        db.db_name,
        arw_empty_rewrite_db(),
      )
    Some(_) => arw_warn_create_hintdb.warn(db)
  }
}

///|
/// [classify_db db]
fn arw_classify_db(db : ArwDbObj) -> @library.Substitutivity {
  if db.db_local {
    Dispose
  } else {
    Substitute
  }
}

///|
/// [inDB]
let arw_in_db : (ArwDbObj) -> @clib.Dyn = @library.declare_object({
  ..@library.default_object("AUTOREWRITE_DB"),
  cache_function: arw_cache_db,
  load_function: (_, x) => arw_cache_db(x),
  subst_function: (_, x) => x,
  classify_function: arw_classify_db,
})

///|
/// [create_rewrite_hint_db ~local ~name]
pub fn create_rewrite_hint_db(local_~ : Bool, name~ : String) -> Unit raise {
  let hint = { db_local: local_, db_name: name }
  @library.Lib::add_leaf(arw_in_db(hint))
}

///|
/// [cache_hintrewrite (rbase, lrl)]: functions necessary to the library
/// object declaration.
fn arw_cache_hintrewrite(x : (String, @list.List[RewRule])) -> Unit {
  let (rbase, lrl) = x
  let base = match arw_raw_find_base(rbase) {
    Some(b) => b
    None => arw_empty_rewrite_db()
  }
  let fold = (accu : ArwRewriteDb, r : RewRule) => {
    rdb_hintdn: arw_hintdn_add(
      @library.Global::env(),
      r.rew_pat,
      r,
      accu.rdb_hintdn,
    ),
    rdb_order: accu.rdb_order.insert(r.rew_id, accu.rdb_maxuid),
    rdb_maxuid: accu.rdb_maxuid + 1,
  }
  let base = lrl.fold(init=base, fold)
  arw_rewtab.val = arw_rewtab.val.insert(rbase, base)
}

///|
/// [subst_hintrewrite (subst, (rbase, list))]
fn arw_subst_hintrewrite(
  subst : @kernel.Substitution,
  node : (String, @list.List[RewRule]),
) -> (String, @list.List[RewRule]) {
  let (rbase, list) = node
  let subst_hint = (hint : RewRule) => {
    let _id = @kernel.subst_kn(subst, hint.rew_id)
    let cst = @kernel.subst_mps(subst, hint.rew_lemma)
    let typ = @kernel.subst_mps(subst, hint.rew_type)
    let pat = @kernel.subst_mps(subst, hint.rew_pat)
    // non-raising closure (Libobject [subst_function])
    let t = hint.rew_tac.map(t => Gentactic::subst(subst, t) catch {
      e => abort("subst_hintrewrite: " + e.to_string())
    })
    { ..hint, rew_lemma: cst, rew_type: typ, rew_pat: pat, rew_tac: t }
  }
  (rbase, list.map(subst_hint))
}

///|
/// [inHintRewrite]: declaration of the Hint Rewrite library object.
let arw_in_hint_rewrite : ((@library.Locality, (String, @list.List[RewRule]))) -> @clib.Dyn = @library.declare_object(
  @library.object_with_locality(
    cat=hint_cat,
    "HINT_REWRITE_GLOBAL",
    cache=x => arw_cache_hintrewrite(x),
    subst=Some(arw_subst_hintrewrite),
    discharge=_ => abort("Assert_failure: Autorewrite.inHintRewrite discharge"),
  ),
)

///|
/// [hypinfo]
priv struct ArwHypinfo {
  hyp_ty : @kernel.Constr
  hyp_pat : @kernel.Constr
}

///|
/// [decompose_applied_relation env sigma c ctype left2right]
fn arw_decompose_applied_relation(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctype : @kernel.Constr,
  left2right : Bool,
) -> ArwHypinfo? raise {
  let find_rel = (ty : @kernel.Constr) => {
    // FIXME: this is nonsense, we generate evars and then we drop the
    // corresponding evarmap. This sometimes works because [Term_dnet]
    // performs evar surgery via [Termops.filtering].
    let (sigma, ty) = make_evar_clause(env, sigma, ty)
    let (_, args) = @engine.decompose_app_e(sigma, ty.cl_concl)
    let len = args.length()
    if 2 <= len {
      let c1 = args[len - 2]
      let c2 = args[len - 1]
      Some(if left2right { c1 } else { c2 })
    } else {
      None
    }
  }
  match find_rel(ctype) {
    Some(c) => Some({ hyp_pat: c, hyp_ty: ctype })
    None => {
      // Search for underlying eq
      let (ctx, t_) = @pretyping.whd_decompose_prod_decls(env, sigma, ctype)
      let ctype = @engine.it_mk_prod_or_letin_e(t_, ctx)
      match find_rel(ctype) {
        Some(c) => Some({ hyp_pat: c, hyp_ty: ctype })
        None => None
      }
    }
  }
}

///|
/// [find_applied_relation ?loc env sigma c left2right]
fn arw_find_applied_relation(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  left2right : Bool,
) -> ArwHypinfo raise {
  let ctype = @pretyping.get_type_of(env, sigma, c)
  match arw_decompose_applied_relation(env, sigma, ctype, left2right) {
    Some(c) => c
    None =>
      @lib.CErrors::user_err(
        loc?,
        @lib.str("The type") +
        @lib.spc() +
        @printing.pr_econstr_env(env, sigma, ctype) +
        @lib.spc() +
        @lib.str("of this term does not end with an applied relation."),
      )
  }
}

///|
/// [raw_rew_rule]
pub type RawRewRule = @lib.CAst[
  ((@kernel.Constr, @engine.SortContextSet), Bool, RawGenericTactic?),
]

///|
/// [add_rew_rules ~locality base lrul]: to add rewriting rules to a base.
pub fn add_rew_rules(
  locality~ : @library.Locality,
  base : String,
  lrul : @list.List[RawRewRule],
) -> Unit raise {
  @library.check_locality_nodischarge(locality)
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let intern = (tac : RawGenericTactic) => Gentactic::intern(
    strict=true,
    env,
    tac,
  )
  let map = (r : RawRewRule) => {
    let loc = r.loc
    let ((c, ctx), b, t) = r.v
    let sigma = sigma.merge_sort_context_set(src=Internal, UnivRigid, ctx)
    let info = arw_find_applied_relation(loc?, env, sigma, c, b)
    let pat = info.hyp_pat
    let uid = arw_fresh_key()
    let rew_tac = match t {
      None => None
      Some(t) => Some(intern(t))
    }
    {
      rew_id: uid,
      rew_lemma: c,
      rew_type: info.hyp_ty,
      rew_pat: pat,
      rew_ctx: ctx,
      rew_vars: env.global_vars_set(c),
      rew_l2r: b,
      rew_tac,
    }
  }
  let lrul = lrul.map(map)
  @library.Lib::add_leaf(arw_in_hint_rewrite((locality, (base, lrul))))
}

///|
/// [check_declared db]
fn arw_check_declared(db : String) -> Unit raise {
  if !arw_rewtab.val.contains(db) {
    arw_warn_implicit_create_hint_db.warn(db)
  }
}

///|
/// [add_rewrite_hint ~locality ~poly bases ort t lcsr]
pub fn add_rewrite_hint(
  locality~ : @library.Locality,
  poly~ : @engine.PolyFlags,
  bases : @list.List[String],
  ort : Bool,
  t : RawGenericTactic?,
  lcsr : @list.List[@interp.ConstrExpr],
) -> Unit raise {
  for b in bases {
    arw_check_declared(b)
  }
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let f = (ce : @interp.ConstrExpr) => {
    let (c, ctx) = @interp.interp_constr(env, sigma, ce)
    let c = @engine.to_constr(sigma, c)
    let (c, ctx) = {
      let ctx = ctx.sort_context_set()
      if poly.univ_poly() {
        (c, ctx)
      } else {
        // This is a global universe context that shouldn't be refreshed at
        // every use of the hint, declare it globally.
        let (ctx, subst) = @engine.globalize_context_set({
          levels: ctx.levels,
          constraints: ctx.csts.univs,
        })
        @library.Global::push_context_set(ctx)
        (
          @kernel.subst_univs_level_constr(
            @kernel.SortLevelSubst::of_levels(subst),
            c,
          ),
          @engine.empty_sort_context,
        )
      }
    }
    @lib.CAst::make(((c, ctx), ort, t), loc?=@interp.constr_loc(ce))
  }
  let eqs = lcsr.map(f)
  for base in bases {
    add_rew_rules(locality~, base, eqs)
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(arw_rewtab)
  @clib.keep_alive(arw_fresh_key_counter)
  @clib.keep_alive(arw_warn_create_hintdb)
  @clib.keep_alive(arw_warn_implicit_create_hint_db)
  @clib.keep_alive(arw_in_db)
  @clib.keep_alive(arw_in_hint_rewrite)
}
