// Port of vernac/comFixpoint.ml (+ comFixpoint.mli): the commands
// [Fixpoint] and [CoFixpoint], including [Program Fixpoint] with a
// well-founded relation or a measure (encapsulated under
// [Program.Wf.Fix_sub]).
//
// Deviations:
// - The polymorphic record [('constr, 'relevance) fix_data] is used at
//   [EConstr.t]/[Constr.t] (the same MoonBit type) and [Evd.erelevance]/
//   [Sorts.relevance] (also the same): it is the private struct [CfixData].
// - The [('a, 'b) union] of [partial_order] is the private enum
//   [CfixUnion]; [partial_order] is specialised to identifiers.
// - [List.assoc_f] raising [Not_found] in [partial_order] is an [Option]
//   (no other [Not_found] can reach the handler).
// - [lt_ref] (a module-level [qualid] built with [qualid_of_string]) is
//   computed when it is used.
// - [Option.get] on [None], [List.hd []], the [Invalid_argument] of the
//   [List.mapN]/[fold_leftN] functions on lists of different lengths and
//   [assert false] abort.

///|
/// [check_duplicate fixlnames]
fn cfix_check_duplicate(fixlnames : @list.List[Lident]) -> Unit raise {
  // [first_dup lident_eq [] fixlnames]
  let prefix : Array[String] = []
  for x in fixlnames {
    if prefix.contains(x.v) {
      @lib.CErrors::user_err(
        loc?=x.loc,
        @lib.str("An entry of name ") +
        @lib.str(x.v) +
        @lib.str(" already exists in the mutual block."),
      )
    }
    prefix.push(x.v)
  }
}

///|
/// [('a,'b) union] used by [partial_order]: [Inl y] means "in the same
/// class as [y]", [Inr l] collects the elements greater than the key.
priv enum CfixUnion {
  Inl(String)
  Inr(@list.List[String])
}

///|
/// [List.mem_f Id.equal x l]
fn cfix_mem(x : String, l : @list.List[String]) -> Bool {
  l.iter().any(y => x == y)
}

///|
/// [List.add_set Id.equal x l]
fn cfix_add_set(x : String, l : @list.List[String]) -> @list.List[String] {
  if cfix_mem(x, l) {
    l
  } else {
    l.prepend(x)
  }
}

///|
/// [List.remove Id.equal x l]
fn cfix_remove(x : String, l : @list.List[String]) -> @list.List[String] {
  l.filter(y => !(x == y))
}

///|
/// [List.union Id.equal l1 l2]
fn cfix_union(
  l1 : @list.List[String],
  l2 : @list.List[String],
) -> @list.List[String] {
  l1.filter(a => !cfix_mem(a, l2)).concat(l2)
}

///|
/// [List.assoc_f Id.equal y res] ([None] for [Not_found])
fn cfix_assoc(y : String, res : @list.List[(String, CfixUnion)]) -> CfixUnion? {
  for p in res {
    if y == p.0 {
      return Some(p.1)
    }
  }
  None
}

///|
/// [List.remove_assoc_f Id.equal y res]: removes the first binding of [y].
fn cfix_remove_assoc(
  y : String,
  res : @list.List[(String, CfixUnion)],
) -> @list.List[(String, CfixUnion)] {
  let acc : Array[(String, CfixUnion)] = []
  let mut found = false
  for p in res {
    if !found && y == p.0 {
      found = true
    } else {
      acc.push(p)
    }
  }
  if found {
    @list.List(acc)
  } else {
    res
  }
}

///|
/// The [browse] loop of [partial_order].
fn cfix_browse(
  x : String,
  res : @list.List[(String, CfixUnion)],
  xge_ : @list.List[String],
  xge : @list.List[String],
) -> @list.List[(String, CfixUnion)] {
  match xge {
    Empty => {
      let res = res.map(r => {
        match r {
          (z, Inr(zge)) if cfix_mem(x, zge) => (z, Inr(cfix_union(zge, xge_)))
          r => r
        }
      })
      res.prepend((x, Inr(xge_)))
    }
    More(y, tail=xge) => cfix_link(x, res, xge_, xge, y)
  }
}

///|
/// The [link] loop of [partial_order].
fn cfix_link(
  x : String,
  res : @list.List[(String, CfixUnion)],
  xge_ : @list.List[String],
  xge : @list.List[String],
  y : String,
) -> @list.List[(String, CfixUnion)] {
  match cfix_assoc(y, res) {
    Some(Inl(z)) => cfix_link(x, res, xge_, xge, z)
    Some(Inr(yge)) =>
      if cfix_mem(x, yge) {
        let res = cfix_remove_assoc(y, res)
        let res = res.map(r => {
          match r {
            (z, Inl(t)) => if t == y { (z, Inl(x)) } else { (z, Inl(t)) }
            (z, Inr(zge)) =>
              if cfix_mem(y, zge) {
                (z, Inr(cfix_add_set(x, cfix_remove(y, zge))))
              } else {
                (z, Inr(zge))
              }
          }
        })
        cfix_browse(x, res.prepend((y, Inl(x))), xge_, cfix_union(xge, yge))
      } else {
        cfix_browse(x, res, cfix_add_set(y, cfix_union(xge_, yge)), xge)
      }
    None => cfix_browse(x, res, cfix_add_set(y, xge_), xge)
  }
}

///|
/// [partial_order Id.equal l]: maps a preorder (a list of associations
/// [(x, [y1;...;yn])] meaning [x<=y1, ..., x<=yn]) to a partial order: a
/// list of associations [(x, Inr [y1;...;yn])] collecting all distinct [yi]
/// greater than [x], or [(x, Inl y)] meaning that [x] is in the same class
/// as [y].
fn cfix_partial_order(
  l : @list.List[(String, @list.List[String])],
) -> @list.List[(String, CfixUnion)] {
  match l {
    Empty => @list.List([])
    More((x, xge), tail=rest) =>
      cfix_browse(x, cfix_partial_order(rest), @list.List([]), xge)
  }
}

///|
fn cfix_string_of_kind(kind : @interp.LogicalKind) -> String {
  match kind {
    IsDefinition(Fixpoint) => "fixpoint"
    IsDefinition(CoFixpoint) => "cofixpoint"
    _ => "declaration"
  }
}

///|
fn cfix_non_full_mutual_message(
  x : String,
  xge : @list.List[String],
  y : String,
  yge : @list.List[String],
  kind : @interp.LogicalKind,
  rest : @list.List[(String, CfixUnion)],
) -> @lib.Pp {
  let reason = if cfix_mem(x, yge) {
    @lib.str(y) +
    @lib.str(" depends on ") +
    @lib.str(x) +
    @lib.strbrk(" but not conversely")
  } else if cfix_mem(y, xge) {
    @lib.str(x) +
    @lib.str(" depends on ") +
    @lib.str(y) +
    @lib.strbrk(" but not conversely")
  } else {
    @lib.str(y) +
    @lib.str(" and ") +
    @lib.str(x) +
    @lib.strbrk(" are not mutually dependent")
  }
  let e = if rest.is_empty() { reason } else { @lib.strbrk("e.g., ") + reason }
  let w = if !(kind is IsDefinition(CoFixpoint)) {
    @lib.strbrk("Well-foundedness check may fail unexpectedly.") + @lib.fnl()
  } else {
    @lib.mt()
  }
  @lib.strbrk("Not a fully mutually defined ") +
  @lib.str(cfix_string_of_kind(kind)) +
  @lib.fnl() +
  @lib.str("(") +
  e +
  @lib.str(").") +
  @lib.fnl() +
  w
}

///|
let cfix_warn_non_full_mutual : @lib.WarnMsg[
  (
    String,
    @list.List[String],
    String,
    @list.List[String],
    @interp.LogicalKind,
    @list.List[(String, CfixUnion)],
  ),
] = @lib.CWarnings::create(
  name="non-full-mutual",
  category=@lib.CoreCategories::fixpoints(),
  a => {
    let (x, xge, y, yge, kind, rest) = a
    cfix_non_full_mutual_message(x, xge, y, yge, kind, rest)
  },
)

///|
let cfix_warn_non_recursive : @lib.WarnMsg[(String, @interp.LogicalKind)] = @lib.CWarnings::create(
  name="non-recursive",
  category=@lib.CoreCategories::fixpoints(),
  a => {
    let (_, kind) = a
    @lib.strbrk("Not a truly recursive ") +
    @lib.str(cfix_string_of_kind(kind)) +
    @lib.str(".")
  },
)

///|
/// [check_true_recursivity env evd ~kind fixl]
fn cfix_check_true_recursivity(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  kind~ : @interp.LogicalKind,
  fixl : @list.List[(Lident, @kernel.Constr)],
) -> Unit raise {
  let names = fixl.map(p => p.0)
  let preorder = fixl.map(p => {
    let (id, def) = p
    (
      id.v,
      names.filter_map(id_ => {
        if @engine.occur_var(env, evd, id_.v, def) {
          Some(id_.v)
        } else {
          None
        }
      }),
    )
  })
  let po = cfix_partial_order(preorder)
  match po.filter(p => p.1 is Inr(_)) {
    More((x, Inr(xge)), tail=More((y, Inr(yge)), tail=rest)) =>
      cfix_warn_non_full_mutual.warn((x, xge, y, yge, kind, rest))
    _ =>
      match po {
        More((x, Inr(Empty)), tail=Empty) =>
          cfix_warn_non_recursive.warn((x, kind))
        _ => ()
      }
  }
}

// Utilities for Program Fixpoint with wf or measure --------------------------

///|
fn cfix_annot(id : String) -> @kernel.BinderAnnot {
  { name: Name(id), relevance: Relevant, }
}

///|
fn cfix_well_founded(
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let r = @library.lib_ref("core.wf.well_founded")
  sigma.fresh_global(@library.Global::env(), r)
}

///|
/// [mkSubset sigma name typ prop]
fn cfix_mk_subset(
  sigma : @engine.EvarMap,
  name : String,
  typ : @kernel.Constr,
  prop : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, app_h) = sigma.fresh_global(
    @library.Global::env(),
    @library.build_sigma().typ,
  )
  (sigma, @kernel.mk_app(app_h, [typ, Lambda(cfix_annot(name), typ, prop)]))
}

///|
/// [ensure_program ()]
fn cfix_ensure_program() -> (@kernel.GlobRef, @kernel.GlobRef) raise {
  // OCaml evaluates the pair right to left
  let refs = try {
    let mr = @library.lib_ref("program.wf.mr")
    let fs = @library.lib_ref("program.wf.fix_sub")
    (fs, mr)
  } catch {
    @library.NotFoundRef(r) =>
      @lib.CErrors::user_err(
        @lib.str(r) +
        @lib.spc() +
        @lib.str("not registered,") +
        @lib.spc() +
        @lib.str("you should try requiring library Corelib.Program.Wf."),
      )
  }
  refs
}

///|
let cfix_recproofid : String = "recproof"

///|
let cfix_argname : String = "recarg"

///|
fn cfix_rel_ctx(l : @list.List[@kernel.RelDecl]) -> @kernel.RelContext {
  { decls: l, }
}

///|
/// [encapsulate_Fix_sub env sigma recname ctx body ccl (extradecl, rel,
/// relargty, measure_body)]
fn cfix_encapsulate_fix_sub(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  recname : String,
  ctx : @kernel.RelContext,
  body : @kernel.Constr,
  ccl : @kernel.Constr,
  wf : (@kernel.RelDecl, @kernel.Constr, @kernel.Constr, @kernel.Constr),
) -> (@engine.EvarMap, @kernel.RelContext, @kernel.Constr, @kernel.Constr) raise {
  let (extradecl, rel, relargty, measure_body) = wf
  let len = ctx.length()
  let (fix_sub_ref, measure_on_r_ref) = cfix_ensure_program()
  // We curry the binders [x1:A1;...;xn:An] into
  // [x:{x1&...&xn};x1:=x.1;...;xn:=x.2...2]; argtyp is [{x1&...&xn}],
  // letbinders is [x1:=x.1;...;xn:=x.2...2], argvalue is
  // [(x.1,...,x.2...2)]
  let (
    sigma,
    letbinders,
    { telescope_type: tuple_type, telescope_value: tuple_value, },
  ) = @pretyping.telescope(env, sigma, ctx.decls)
  let tupled_ctx = cfix_rel_ctx(
    letbinders.concat(
      @list.List([LocalAssum(cfix_annot(cfix_argname), tuple_type)]),
    ),
  )
  // The function measure has type [tuple_type -> relargty]
  let measure = @kernel.it_mk_lambda_or_letin(measure_body, tupled_ctx)
  // The relation wf_rel_measure is [fun x y => rel (measure x) (measure y)]
  let (sigma, comb) = sigma.fresh_global(
    @library.Global::env(),
    measure_on_r_ref,
  )
  let rel_measure = @kernel.mk_app(comb, [tuple_type, relargty, rel, measure])
  // The statement that rel_measure is well-founded
  let (sigma, wf_term) = cfix_well_founded(sigma)
  let wf_type = @kernel.mk_app(wf_term, [tuple_type, rel_measure])
  // A combinator building [rel (measure x) (measure y)]
  let tupled_measure_body = @kernel.it_mk_lambda_or_letin(
    measure_body,
    cfix_rel_ctx(letbinders),
  )
  let make_applied_rel = (x : @kernel.Constr, y : @kernel.Constr) => {
    @kernel.mk_app(rel, [
      @kernel.subst1(x, tupled_measure_body),
      @kernel.subst1(y, tupled_measure_body),
    ])
  }
  // Conclusion of fixpoint in currified context
  let tupled_ccl = @kernel.it_mk_lambda_or_letin(ccl, cfix_rel_ctx(letbinders))
  // Making Fix_sub ready to take the extended body as argument
  let (sigma, fix_sub) = {
    let (sigma, fix_sub_term) = sigma.fresh_global(
      @library.Global::env(),
      fix_sub_ref,
    )
    let typeclass_candidate = @pretyping.is_maybe_class_type(
      env, sigma, wf_type,
    )
    let (sigma, wf_proof) = @engine.new_evar(
      typeclass_candidate~,
      env,
      sigma,
      src=(
        None,
        QuestionMark({
          ..@engine.default_question_mark,
          qm_obligation: Define(false),
        }),
      ),
      wf_type,
    )
    let (ev, _) = @engine.dest_evar(sigma, wf_proof) catch {
      _ => abort("destEvar")
    }
    let sigma = sigma.set_obligation_evar(ev)
    let ccl_pred : @kernel.Constr = Lambda(
      cfix_annot(cfix_argname),
      tuple_type,
      tupled_ccl,
    )
    let def = @kernel.mk_app(fix_sub_term, [
      tuple_type, rel_measure, wf_proof, ccl_pred,
    ])
    (sigma, def)
  }
  let arg : @kernel.RelDecl = LocalAssum(cfix_annot(cfix_argname), tuple_type)
  let argid_ = cfix_argname + "'"
  let (sigma, wfa) = {
    let (sigma, ss_term) = cfix_mk_subset(
      sigma,
      argid_,
      tuple_type,
      make_applied_rel(Rel(1), Rel(2)),
    )
    (sigma, @kernel.RelDecl::LocalAssum(cfix_annot(argid_), ss_term))
  }
  let (sigma, fix_sub_f_sub_ctx) = {
    let (sigma, proj) = sigma.fresh_global(
      @library.Global::env(),
      @library.build_sigma().proj1,
    )
    let wfargpred : @kernel.Constr = Lambda(
      cfix_annot(argid_),
      tuple_type,
      make_applied_rel(Rel(1), Rel(3)),
    )
    // in wfarg :: arg :: before
    let projection = @kernel.mk_app(proj, [tuple_type, wfargpred, Rel(1)])
    let ccl_on_smaller_arg = @kernel.substl(
      [projection],
      @kernel.it_mk_lambda_or_letin(ccl, cfix_rel_ctx(letbinders)),
    )
    // substitute the projection of wfarg for something, now ccl_let is in
    // wfarg :: arg
    let ccl_on_smaller_arg = @kernel.it_mk_prod_or_letin(
      ccl_on_smaller_arg,
      cfix_rel_ctx(@list.List([wfa])),
    )
    let recname_ = @engine.add_suffix(recname, "'")
    let smaller_arg : @kernel.RelDecl = LocalAssum(
      cfix_annot(recname_),
      ccl_on_smaller_arg,
    )
    (
      sigma,
      @kernel.lift_rel_context(1, cfix_rel_ctx(letbinders)).decls.concat(
        @list.List([smaller_arg, arg]),
      ),
    )
  }
  let (sigma, curryfier_body, curryfier_ty) = {
    // In tupled_context where the function argument of Fix_sub (argid'),
    // is inserted, that is, all expanded: [recarg;argid';letbinders],
    // build the curryfying combinator
    // [fun ctx (recproof : rel (measure ctx) (measure tupled_context)) =>
    //  argid' (tuple_value,recproof)]
    // of type
    // [forall ctx (recproof : rel (measure ctx) (measure tupled_context))
    //  => ccl]
    let (sigma, intro) = sigma.fresh_global(
      @library.Global::env(),
      @library.build_sigma().intro,
    )
    let app = {
      let wfpred : @kernel.Constr = Lambda(
        cfix_annot(argid_),
        tuple_type,
        make_applied_rel(Rel(1), Rel(2 * len + 4)),
      )
      // Build the sig pair [exist _ tuple_value recproof]
      let arg = @kernel.mk_app(intro, [
        tuple_type,
        wfpred,
        @kernel.lift(1, tuple_value),
        Rel(1),
      ])
      // Build the body of combinator
      // (recproof + orig binders + current binders)
      @kernel.mk_app(Rel(2 * len + 2), [arg])
    }
    let extended_ctx = ctx.push(extradecl)
    let body = @kernel.it_mk_lambda_or_letin(app, extended_ctx)
    let ty = @kernel.it_mk_prod_or_letin(@kernel.lift(1, ccl), extended_ctx)
    (sigma, body, ty)
  }
  // Rephrase the body of the fixpoint as dependent in the telescope
  let body_ctx = cfix_rel_ctx(
    fix_sub_f_sub_ctx.prepend(
      LocalDef(cfix_annot(recname), curryfier_body, curryfier_ty),
    ),
  )
  let intern_body_lam = @kernel.it_mk_lambda_or_letin(body, body_ctx)
  // Instantiate the argument Fix_sub_F of Fix_sub with the body of the
  // fixpoint
  let (sigma, fix_sub) = @pretyping.solve_evars(
    env,
    sigma,
    @kernel.mk_app(fix_sub, [intern_body_lam]),
  )
  (sigma, tupled_ctx, tuple_value, fix_sub)
}

///|
/// [CVars.replace_vars var_alist x]
fn cfix_replace_vars(
  var_alist : @list.List[(String, @kernel.Constr)],
  x : @kernel.Constr,
) -> @kernel.Constr {
  if var_alist.is_empty() {
    return x
  }
  fn substrec(n : Int32, c : @kernel.Constr) -> @kernel.Constr {
    match c {
      Var(id) =>
        match var_alist.iter().find_first(p => p.0 == id) {
          Some((_, v)) => @kernel.lift(n, v)
          None => c
        }
      _ => @kernel.map_with_binders(k => k + 1, substrec, n, c)
    }
  }

  substrec(0, x)
}

///|
/// [build_wellfounded env sigma poly udecl recname ctx body ccl impls
/// rel_measure]
fn cfix_build_wellfounded(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  poly : @engine.PolyFlags,
  udecl : @engine.UniverseDecl,
  lrecname : Lident,
  ctx : @kernel.RelContext,
  body : @kernel.Constr,
  ccl : @kernel.Constr,
  impls : @interp.ManualImplicits,
  rel_measure : (
    @kernel.RelDecl,
    @kernel.Constr,
    @kernel.Constr,
    @kernel.Constr,
  ),
) -> (
  @engine.EvarMap,
  Lident,
  @kernel.Constr,
  @kernel.Constr,
  @interp.ManualImplicits,
  ObligationInfo,
  DeclareHook?,
) raise {
  let recname = lrecname.v
  let loc = lrecname.loc
  let len = ctx.length()
  // Restore body in the context of binders + extradecl
  let (_, body) = @engine.decompose_lambda_n_decls_e(sigma, len + 1, body)
  // Restore ccl in the context of binders
  let ccl = @kernel.subst1(
    Rel(1),
    @engine.decompose_prod_n_decls_e(sigma, len + 1, ccl).1,
  )
  // Apply the body to Program.Wf.Fix_sub
  let (sigma, tupled_ctx, tuple_value, def) = cfix_encapsulate_fix_sub(
    env, sigma, recname, ctx, body, ccl, rel_measure,
  )
  // Turn everything to constr
  let ctx = @engine.nf_rel_context_evar(sigma, ctx)
  let tupled_ctx = @engine.nf_rel_context_evar(sigma, tupled_ctx)
  let ccl = @engine.nf_evar(sigma, ccl)
  let tuple_value = @engine.nf_evar(sigma, tuple_value)
  // Decide if using a curryfied indirection via recname_func
  let (recname_func, typ) = if len > 1 {
    (
      @engine.add_suffix(recname, "_func"),
      @kernel.it_mk_prod_or_letin(ccl, tupled_ctx),
    )
  } else {
    (recname, @kernel.it_mk_prod_or_letin(ccl, ctx))
  }
  let (body, typ, _uctx, evmap, obls) = Obls::prepare_obligations(
    name=recname_func,
    poly,
    body=def,
    types=typ,
    env,
    sigma,
  )
  let (hook, impls) = if len > 1 {
    let hook = (s : DeclareHookS) => {
      let { dref, uctx, obls, .. } = s
      let update = (c : @kernel.Constr) => {
        cfix_replace_vars(
          obls,
          evmap(
            id => Var(id),
            @engine.nf_evar(@engine.EvarMap::from_ustate(uctx), c),
          ),
        )
      }
      let tuple_value = update(tuple_value)
      let ccl = update(ccl)
      let ctx = cfix_rel_ctx(
        ctx.decls.map(d => {
          match d {
            LocalAssum(na, t) =>
              @kernel.RelDecl::LocalAssum(
                {
                  ..na,
                  relevance: @engine.ERelevance::kind(sigma, na.relevance),
                },
                update(t),
              )
            LocalDef(na, b, t) =>
              LocalDef(
                {
                  ..na,
                  relevance: @engine.ERelevance::kind(sigma, na.relevance),
                },
                update(b),
                update(t),
              )
          }
        }),
      )
      let univs = uctx.check_univ_decl(poly~, udecl)
      let h_body = {
        let inst = match univs.0 {
          PolymorphicEntry(uctx) => uctx.instance
          MonomorphicEntry(_) => @kernel.empty_instance
        }
        @kernel.mk_ref(dref, inst)
      }
      let body = @kernel.it_mk_lambda_or_letin(
        @kernel.mk_app(h_body, [tuple_value]),
        ctx,
      )
      let ty = @kernel.it_mk_prod_or_letin(ccl, ctx)
      let ce = definition_entry(types=ty, univs~, body)
      // FIXME: include locality
      let c = declare_constant(
        loc?,
        name=recname,
        kind=IsDefinition(Definition),
        DefinitionEntry(ce),
      )
      let gr : @kernel.GlobRef = ConstRef(c)
      if @interp.is_implicit_args() || !impls.is_empty() {
        @interp.declare_manual_implicits(false, gr, impls)
      }
    }
    (Some(DeclareHook::make(hook)), @list.List([]))
  } else {
    (None, impls)
  }
  (sigma, @lib.CAst::make(loc?, recname_func), body, typ, impls, obls, hook)
}

// Interpretation of Co/Fixpoint ------------------------------------------------

///|
/// [lt_ref]
fn cfix_lt_ref() -> @library.Qualid {
  @library.qualid_of_string("Init.Peano.lt") catch {
    _ => abort("qualid_of_string")
  }
}

///|
/// [position_of_argument ctx binders na]
fn cfix_position_of_argument(
  ctx : @kernel.RelContext,
  binders : @list.List[@interp.LocalBinderExpr],
  na : Lident,
) -> Int32 raise {
  let name : @kernel.Name = Name(na.v)
  // [Context.Rel.fold_outside]: from the outermost declaration
  let mut n = 0
  for decl in ctx.decls.to_array().rev() {
    let same = decl.name() == name
    match (decl.get_value(), same) {
      (None, true) => return n
      (Some(_), true) => {
        let loc = @interp.names_of_local_binders(binders)
          .iter()
          .find_first(id => id.v == name)
          .map(id => id.loc)
        let loc = match loc {
          Some(loc) => loc
          None => na.loc
        }
        @lib.CErrors::user_err(
          loc?,
          @lib.str(name.to_string()) +
          @lib.str(" must be a proper parameter and not a local definition."),
        )
      }
      (None, false) => n = n + 1
      // let-ins don't count
      (Some(_), false) => ()
    }
  }
  @lib.CErrors::user_err(
    loc?=na.loc,
    @lib.str("No parameter named ") + @lib.str(na.v) + @lib.str("."),
  )
}

///|
/// [find_rec_annot ~program_mode ~function_mode env sigma fix ctx typ
/// order]: interprets the index of a recursion order annotation.
fn cfix_find_rec_annot(
  program_mode~ : Bool,
  function_mode~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  fix : RecursiveExprGen,
  ctx : @kernel.RelContext,
  typ : @kernel.Constr,
  order : @interp.FixpointOrderExpr?,
) -> ((@interp.ConstrExpr, @interp.ConstrExpr)?, @list.List[Int32]) raise {
  ignore(program_mode)
  let loc = fix.fname.loc
  let binders = fix.binders
  match order {
    None => {
      let (ctx_, _) = @pretyping.whd_decompose_prod_decls(
        env.push_rel_context(ctx),
        sigma,
        typ,
      )
      let n = ctx.nhyps() + ctx_.nhyps()
      if n == 0 {
        @lib.CErrors::user_err(
          loc?,
          @lib.str("A fixpoint needs at least one parameter."),
        )
      }
      (None, @list.List(Array::makei(n, i => i)))
    }
    Some({ v: rec_order, loc, }) => {
      let default_order = (r : @interp.ConstrExpr?) => {
        match r {
          Some(r) => r
          None =>
            @lib.CAst::make(@interp.ConstrExprR::CRef(cfix_lt_ref(), None))
        }
      }
      match rec_order {
        CStructRec(na) =>
          (None, @list.List([cfix_position_of_argument(ctx, binders, na)]))
        CWfRec(na, r) =>
          if function_mode {
            (None, @list.List([]))
          } else {
            // useless for Program: will use Fix_sub
            (Some((r, @interp.mk_ident_c(na.v))), @list.List([]))
          }
        CMeasureRec(na, mes, rfel) =>
          if function_mode {
            match (binders, na) {
              (
                More(
                  CLocalDef({ v: Name(_), .. }, _, _, _)
                  | CLocalAssum(More({ v: Name(_), .. }, tail=Empty), _, _, _),
                  tail=Empty,
                ),
                None,
              ) => ()
              (_, None) =>
                @lib.CErrors::user_err(
                  loc?,
                  @lib.str(
                    "Decreasing argument must be specified in measure clause.",
                  ),
                )
              // check that the name exists
              (_, Some(na)) =>
                ignore(cfix_position_of_argument(ctx, binders, na))
            }
            // Dummy
            (None, @list.List([]))
          } else {
            let r = match (na, rfel) {
              (Some(id), None) => {
                let loc = id.loc
                @lib.CAst::make(
                  loc?,
                  @interp.ConstrExprR::CRef(
                    @library.qualid_of_ident(loc?, id.v),
                    None,
                  ),
                )
              }
              (Some(_), Some(_)) =>
                @lib.CErrors::user_err(
                  loc?,
                  @lib.str("Measure takes three arguments only in Function."),
                )
              (None, rfel) => default_order(rfel)
            }
            // useless: will use Fix_sub
            (Some((r, mes)), @list.List([]))
          }
      }
    }
  }
}

///|
/// [interp_rec_annot ~program_mode ~function_mode env sigma fixl ctxl ccll
/// rec_order]
fn cfix_interp_rec_annot(
  program_mode~ : Bool,
  function_mode~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  fixl : @list.List[RecursiveExprGen],
  ctxl : @list.List[@kernel.RelContext],
  ccll : @list.List[@kernel.Constr],
  rec_order : RecursionOrderExpr,
) -> (
  @list.List[(@interp.ConstrExpr, @interp.ConstrExpr)?],
  @pretyping.PossibleGuard,
) raise {
  let nowf = () => fixl.map(_ => None)
  match rec_order {
    // If recursive argument was not given by user, we try all args. An
    // earlier approach was to look only for inductive arguments, but doing
    // it properly involves delta-reduction, and it finally doesn't seem to
    // worth the effort (except for huge mutual fixpoints ?)
    CFixRecOrder(fix_orders) => {
      let fixl = fixl.to_array()
      let ctxl = ctxl.to_array()
      let ccll = ccll.to_array()
      let fix_orders = fix_orders.to_array()
      if ctxl.length() != fixl.length() ||
        ccll.length() != fixl.length() ||
        fix_orders.length() != fixl.length() {
        abort("Invalid_argument: List.map4")
      }
      let fixwf = []
      let possible_guard = []
      for i in 0..<fixl.length() {
        let (wf, g) = cfix_find_rec_annot(
          program_mode~,
          function_mode~,
          env,
          sigma,
          fixl[i],
          ctxl[i],
          ccll[i],
          fix_orders[i],
        )
        fixwf.push(wf)
        possible_guard.push(g)
      }
      (
        @list.List(fixwf),
        {
          possibly_cofix: false,
          possible_fix_indices: @list.List(possible_guard),
        },
      )
    }
    CCoFixRecOrder =>
      (
        nowf(),
        {
          possibly_cofix: true,
          possible_fix_indices: fixl.map(_ => @list.List([])),
        },
      )
    CUnknownRecOrder =>
      (nowf(), find_mutually_recursive_statements(sigma, ctxl, ccll))
  }
}

///|
/// [interp_fix_context ~program_mode ~poly env sigma fix]
fn cfix_interp_fix_context(
  program_mode~ : Bool,
  poly~ : @engine.PolyFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  fix : RecursiveExprGen,
) -> (
  @engine.EvarMap,
  (
    @kernel.Env,
    @kernel.RelContext,
    @interp.InternalizationEnv,
    @interp.ManualImplicits,
  ),
) raise {
  let (sigma, (impl_env, ((env_, ctx), imps, _locs))) = @interp.interp_context_evars(
    program_mode~,
    poly~,
    env,
    sigma,
    fix.binders,
  )
  (sigma, (env_, ctx, impl_env, imps))
}

///|
/// [interp_fix_ccl ~program_mode ~poly sigma impls env fix]
fn cfix_interp_fix_ccl(
  program_mode~ : Bool,
  poly~ : @engine.PolyFlags,
  sigma : @engine.EvarMap,
  impls : @interp.InternalizationEnv,
  env : @kernel.Env,
  fix : RecursiveExprGen,
) -> (
  @engine.EvarMap,
  (@kernel.Constr, @kernel.Relevance, @interp.ManualImplicits),
) raise {
  let flags : @pretyping.InferenceFlags = {
    ..@pretyping.all_no_fail_flags,
    program_mode,
    poly,
  }
  let (sigma, (c, impl_)) = @interp.interp_type_evars_impls(
    flags~,
    impls~,
    env,
    sigma,
    fix.rtype,
  )
  let r = @pretyping.relevance_of_type(env, sigma, c)
  (sigma, (c, r, impl_))
}

///|
/// [interp_fix_body ~program_mode env_rec ctx sigma impls fix ccl]
fn cfix_interp_fix_body(
  program_mode~ : Bool,
  env_rec : @kernel.Env,
  ctx : @kernel.RelContext,
  sigma : @engine.EvarMap,
  impls : @interp.InternalizationEnv,
  fix : RecursiveExprGen,
  ccl : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr?) raise {
  match fix.body_def {
    None => (sigma, None)
    Some(body) => {
      let env_rec_ctx = env_rec.push_rel_context(ctx)
      let (sigma, body) = @interp.interp_casted_constr_evars(
        program_mode~,
        impls~,
        env_rec_ctx,
        sigma,
        body,
        ccl,
      )
      (sigma, Some(@kernel.it_mk_lambda_or_letin(body, ctx)))
    }
  }
}

///|
/// [build_fix_type sigma ctx ccl (_, extradecl)]
fn cfix_build_fix_type(
  sigma : @engine.EvarMap,
  ctx : @kernel.RelContext,
  ccl : @kernel.Constr,
  extra : (Bool, @list.List[@kernel.RelDecl]),
) -> @kernel.Constr {
  let extradecl = extra.1
  let ccl = @kernel.it_mk_prod_or_letin(
    @kernel.lift(extradecl.length(), ccl),
    cfix_rel_ctx(extradecl),
  )
  @engine.nf_evar(sigma, @kernel.it_mk_prod_or_letin(ccl, ctx))
}

///|
/// [build_dummy_fix_type sigma ctx ccl (_, extradecl)]: the extra
/// declarations are smashed to a dummy non-dependent so as not to
/// contribute to the computation of implicit arguments.
fn cfix_build_dummy_fix_type(
  sigma : @engine.EvarMap,
  ctx : @kernel.RelContext,
  ccl : @kernel.Constr,
  extra : (Bool, @list.List[@kernel.RelDecl]),
) -> @kernel.Constr {
  let extradecl = extra.1
  let ccl = @kernel.it_mk_prod_or_letin(
    @kernel.lift(extradecl.length(), ccl),
    cfix_rel_ctx(
      extradecl.map(d => {
        match d {
          LocalAssum(na, _) => @kernel.RelDecl::LocalAssum(na, @kernel.mk_prop)
          LocalDef(na, b, _) => LocalDef(na, b, @kernel.mk_prop)
        }
      }),
    ),
  )
  @engine.nf_evar(sigma, @kernel.it_mk_prod_or_letin(ccl, ctx))
}

///|
/// [encapsulate env sigma r t]: wellfounded definition.
fn cfix_encapsulate(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.Relevance,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Relevance, @kernel.Constr) raise {
  // Would probably be overkill to use a specific fix_proto in SProp when in
  // SProp??
  let fix_proto = (sigma : @engine.EvarMap) => {
    sigma.fresh_global(
      @library.Global::env(),
      @library.lib_ref("program.tactic.fix_proto"),
    )
  }
  let fix_proto_relevance = @engine.ERelevance::relevant()
  let (sigma, sort) = @pretyping.type_of(refresh=true, env, sigma, t)
  try {
    let (sigma, h_term) = fix_proto(sigma)
    let app = @kernel.mk_app(h_term, [sort, t])
    let (sigma, app) = @pretyping.solve_evars(env, sigma, app)
    (sigma, fix_proto_relevance, app)
  } catch {
    e => if @lib.CErrors::noncritical(e) { (sigma, r, t) } else { raise e }
  }
}

///|
/// [('constr, 'relevance) fix_data]
priv struct CfixData {
  fixnames : @list.List[Lident]
  fixrs : @list.List[@kernel.Relevance]
  fixdefs : @list.List[@kernel.Constr?]
  fixtypes : @list.List[@kernel.Constr]
  fixctxs : @list.List[@kernel.RelContext]
  fiximps : @list.List[@interp.ManualImplicits]
  fixntns : @list.List[NotationInterpretationDecl]
  fixwfs : @list.List[
    (@kernel.RelDecl, @kernel.Constr, @kernel.Constr, @kernel.Constr)?,
  ]
}

///|
/// [interp_wf ~program_mode env sigma recname ctx ccl wf]
fn cfix_interp_wf(
  program_mode~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  _recname : String,
  ctx : @kernel.RelContext,
  _ccl : @kernel.Constr,
  wf : (@interp.ConstrExpr, @interp.ConstrExpr)?,
) -> (
  @engine.EvarMap,
  (
    (Bool, @list.List[@kernel.RelDecl]),
    (@kernel.RelDecl, @kernel.Constr, @kernel.Constr, @kernel.Constr)?,
    @interp.ManualImplicits,
  ),
) raise {
  match wf {
    None => (sigma, ((false, @list.List([])), None, @list.List([])))
    Some((r, measure)) => {
      // We have to insert an argument for the measure/wellfoundedness
      // The extra implicit argument
      let impl_ = @lib.CAst::make(
        Some((@kernel.Name::Name(cfix_recproofid), true)),
      )
      // The well-founded relation
      let env_ctx = env.push_rel_context(ctx)
      let (sigma, (rel, _)) = @interp.interp_constr_evars_impls(
        program_mode~,
        env,
        sigma,
        r,
      )
      let relargty = @tactics.is_homogeneous_relation(
        loc?=@interp.constr_loc(r),
        env_ctx,
        sigma,
        rel,
      )
      // The measure
      let (sigma, measure) = @interp.interp_casted_constr_evars(
        program_mode~,
        env_ctx,
        sigma,
        measure,
        relargty,
      )
      let (sigma, after, extradecl) = if program_mode {
        let len = ctx.length()
        let applied_rel_measure = @kernel.mk_app(rel, [
          measure,
          @kernel.lift(len, measure),
        ])
        let extradecl : @kernel.RelDecl = LocalAssum(
          cfix_annot(cfix_recproofid),
          applied_rel_measure,
        )
        (sigma, true, extradecl)
      } else {
        let (sigma, wf_term) = cfix_well_founded(sigma)
        let applied_wf = @kernel.mk_app(wf_term, [relargty, rel])
        let extradecl : @kernel.RelDecl = LocalAssum(
          cfix_annot(cfix_recproofid),
          applied_wf,
        )
        (sigma, false, extradecl)
      }
      (
        sigma,
        (
          (after, @list.List([extradecl])),
          Some((extradecl, rel, relargty, measure)),
          @list.List([impl_]),
        ),
      )
    }
  }
}

///|
fn[A] cfix_nth(l : Array[A], i : Int32, what : String) -> A {
  if i < l.length() {
    l[i]
  } else {
    abort("Invalid_argument: " + what)
  }
}

///|
/// [interp_mutual_definition env ~program_mode ~poly ~function_mode
/// rec_order fixl]
fn cfix_interp_mutual_definition(
  env : @kernel.Env,
  program_mode~ : Bool,
  poly~ : @engine.PolyFlags,
  function_mode~ : Bool,
  rec_order : RecursionOrderExpr,
  fixl : @list.List[RecursiveExprGen],
) -> (
  (
    @kernel.Env,
    @list.List[(@kernel.VarStatus, @kernel.NamedDecl)],
    @engine.EvarMap,
  ),
  (CfixData, @pretyping.PossibleGuard, @engine.UniverseDecl),
) raise {
  let fixlnames = fixl.map(fix => fix.fname)
  let fixnames = fixlnames.map(na => na.v)
  cfix_check_duplicate(fixlnames)
  let fixa = fixl.to_array()
  let n = fixa.length()
  // Interp arities allowing for unresolved types
  let (sigma, decl) = @interp.interp_mutual_univ_decl_opt(
    env,
    fixl.map(f => f.univs),
  )
  let fixenv = []
  let fixctxs = []
  let fixctximpenvs = []
  let fixctximps = []
  let mut sigma = sigma
  for fix in fixa {
    let (sigma1, (env_, ctx, impl_env, imps)) = cfix_interp_fix_context(
      program_mode~,
      poly~,
      env,
      sigma,
      fix,
    )
    sigma = sigma1
    fixenv.push(env_)
    fixctxs.push(ctx)
    fixctximpenvs.push(impl_env)
    fixctximps.push(imps)
  }
  let fixccls = []
  let fixrs = []
  let fixcclimps = []
  for i in 0..<n {
    let (sigma1, (c, r, impl_)) = cfix_interp_fix_ccl(
      program_mode~,
      poly~,
      sigma,
      fixctximpenvs[i],
      fixenv[i],
      fixa[i],
    )
    sigma = sigma1
    fixccls.push(c)
    fixrs.push(r)
    fixcclimps.push(impl_)
  }
  let (fixwfs, possible_guard) = cfix_interp_rec_annot(
    program_mode~,
    function_mode~,
    env,
    sigma,
    fixl,
    @list.List(fixctxs),
    @list.List(fixccls),
    rec_order,
  )
  let fixwfs = fixwfs.to_array()
  let fixnamesa = fixnames.to_array()
  let fixextras = []
  let fixwfs_ = []
  let fixwfimps = []
  for i in 0..<n {
    let (sigma1, (extra, wf, wfimps)) = cfix_interp_wf(
      program_mode~,
      env,
      sigma,
      fixnamesa[i],
      fixctxs[i],
      fixccls[i],
      cfix_nth(fixwfs, i, "List.fold_left4_map"),
    )
    sigma = sigma1
    fixextras.push(extra)
    fixwfs_.push(wf)
    fixwfimps.push(wfimps)
  }
  let fixwfs = fixwfs_
  let fixtypes = Array::makei(n, i => {
    cfix_build_fix_type(sigma, fixctxs[i], fixccls[i], fixextras[i])
  })
  let mut rec_sign : @list.List[(@kernel.VarStatus, @kernel.NamedDecl)] = @list.List([],
  )
  for i in 0..<n {
    let id = fixnamesa[i]
    let (_, extradecl) = fixextras[i]
    let (sigma1, r, t) = if program_mode && extradecl.is_empty() {
      cfix_encapsulate(env, sigma, fixrs[i], fixtypes[i])
    } else {
      (sigma, fixrs[i], fixtypes[i])
    }
    sigma = sigma1
    rec_sign = rec_sign.prepend((ProofVar, NLocalAssum(id, r, t)))
  }
  let rec_sign = rec_sign
  let fixrecimps = Array::makei(n, i => {
    fixctximps[i].concat(fixwfimps[i]).concat(fixcclimps[i])
  })
  let fiximps = Array::makei(n, i => fixctximps[i].concat(fixcclimps[i]))
  // Interp bodies with rollback because temp use of notations/implicit
  let fixntns_ = []
  for fix in fixa {
    for ntn in fix.notations {
      fixntns_.push(prepare_where_notation(ntn))
    }
  }
  let fixntns = @list.List(fixntns_)
  let fixdefs = {
    let force = @list.List(
      fixextras.map(e => {
        let mut s : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
        for d in e.1 {
          match d.name() {
            Name(id) => s = s.insert(id)
            Anonymous => ()
          }
        }
        s
      }),
    )
    let dummy_fixtypes = Array::makei(n, i => {
      cfix_build_dummy_fix_type(sigma, fixctxs[i], fixccls[i], fixextras[i])
    })
    let impls = @interp.compute_internalization_env(
      env,
      sigma,
      force~,
      RefRecursive,
      fixnames,
      @list.List(dummy_fixtypes),
      @list.List(fixrecimps),
    )
    with_syntax_protection(
      _ => {
        for ntn in fixntns {
          set_notation_for_interpretation(env, impls, ntn)
        }
        let defs = []
        for i in 0..<n {
          let mut impls = impls
          for k, v in fixctximpenvs[i] {
            impls = impls.insert(k, v)
          }
          let (after, extradecl) = fixextras[i]
          let (env_, ctx) = if after {
            (
              env,
              cfix_rel_ctx(
                rec_sign.map(p => p.1.to_rel_decl()).concat(fixctxs[i].decls),
              ),
            )
          } else {
            (
              env.push_named_context(rec_sign),
              cfix_rel_ctx(extradecl.concat(fixctxs[i].decls)),
            )
          }
          let (sigma1, def) = cfix_interp_fix_body(
            program_mode~,
            env_,
            ctx,
            sigma,
            impls,
            fixa[i],
            @kernel.lift(extradecl.length(), fixccls[i]),
          )
          sigma = sigma1
          defs.push(def)
        }
        @list.List(defs)
      },
      (),
    )
  }
  // Build the fix declaration block
  let fix : CfixData = {
    fixnames: fixlnames,
    fixrs: @list.List(fixrs),
    fixdefs,
    fixtypes: @list.List(fixtypes),
    fixctxs: @list.List(fixctxs),
    fiximps: @list.List(fiximps),
    fixntns,
    fixwfs: @list.List(fixwfs),
  }
  ((env, rec_sign, sigma), (fix, possible_guard, decl))
}

///|
/// [check_recursive ~kind env evd fix]
fn cfix_check_recursive(
  kind~ : @interp.LogicalKind,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  fix : CfixData,
) -> Unit raise {
  // TO MOVE AT FINAL DEFINITION TIME?
  if fix.fixdefs.iter().all(d => d is Some(_)) &&
    fix.fixwfs.iter().all(w => w is None) {
    let fixdefs = fix.fixdefs.map(d => {
      match d {
        Some(d) => d
        None => abort("Option.get")
      }
    })
    cfix_check_true_recursivity(env, evd, kind~, fix.fixnames.zip(fixdefs))
  }
}

///|
/// [ground_fixpoint env evd fix]
fn cfix_ground_fixpoint(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  fix : CfixData,
) -> CfixData raise {
  @pretyping.check_evars_are_solved(program_mode=false, env, evd)
  let fixrs = fix.fixrs.map(r => @engine.ERelevance::kind(evd, r))
  let fixdefs = fix.fixdefs.map(c => c.map(c => @engine.to_constr(evd, c)))
  let fixtypes = fix.fixtypes.map(c => @engine.to_constr(evd, c))
  { ..fix, fixrs, fixdefs, fixtypes, }
}

///|
/// [ComFixpoint.interp_fixpoint_short rec_order fixpoint_exprl] (for
/// Funind)
pub fn interp_fixpoint_short(
  rec_order : @list.List[@interp.FixpointOrderExpr?],
  fixpoint_exprl : @list.List[RecursiveExprGen],
) -> (@list.List[@kernel.Constr], @engine.EvarMap) raise {
  let env = @library.Global::env()
  let poly = @engine.PolyFlags::default()
  let ((_, _, sigma), (fix, _, _)) = cfix_interp_mutual_definition(
    program_mode=false,
    poly~,
    function_mode=true,
    env,
    CFixRecOrder(rec_order),
    fixpoint_exprl,
  )
  // Instantiate evars and check all are resolved
  let sigma = @pretyping.solve_unif_constraints_with_heuristics(env, sigma)
  let sigma = sigma.minimize_universes()
  let sigma = @pretyping.solve_remaining_evars(
    @pretyping.all_no_fail_flags, env, sigma,
  )
  let typel = cfix_ground_fixpoint(env, sigma, fix).fixtypes
  (typel, sigma)
}

///|
/// [build_recthms fix]
fn cfix_build_recthms(
  fix : CfixData,
) -> @list.List[CInfo[@kernel.Constr]] raise {
  let names = fix.fixnames.to_array()
  let types = fix.fixtypes.to_array()
  let ctxs = fix.fixctxs.to_array()
  let imps = fix.fiximps.to_array()
  let res = []
  for i in 0..<names.length() {
    let { v: name, loc, } = names[i]
    let typ = cfix_nth(types, i, "List.map4")
    let args = cfix_nth(ctxs, i, "List.map4").decls.map(d => d.name())
    let impargs = cfix_nth(imps, i, "List.map4")
    res.push(CInfo::make(loc?, name~, typ~, args~, impargs~))
  }
  @list.List(res)
}

///|
/// [collect_evars_of_term evd c ty]
fn cfix_collect_evars_of_term(
  evd : @engine.EvarMap,
  c : @kernel.Constr,
  ty : @kernel.Constr,
) -> @sorted_set.SortedSet[Int32] {
  @engine.evars_of_term(evd, c).union(@engine.evars_of_term(evd, ty))
}

///|
/// [collect_evars env sigma rec_sign recname def typ]
fn cfix_collect_evars(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rec_sign : @list.List[(@kernel.VarStatus, @kernel.NamedDecl)],
  recname : Lident,
  def : @kernel.Constr,
  typ : @kernel.Constr,
) -> (@kernel.Constr?, @kernel.Constr, ObligationInfo) raise {
  // Generalize by the recursive prototypes
  let deps = cfix_collect_evars_of_term(sigma, def, typ)
  let (evars, _, def, typ) = retrieve_obligations(
    env,
    recname.v,
    sigma,
    rec_sign.length(),
    deps~,
    def,
    typ,
  )
  (Some(def), typ, evars)
}

///|
/// [out_def def]
fn cfix_out_def(def : @kernel.Constr?) -> @kernel.Constr raise {
  match def {
    Some(def) => def
    None =>
      @lib.CErrors::user_err(@lib.str("Program Fixpoint needs defined bodies."))
  }
}

///|
/// [build_program_fixpoint env sigma rec_sign possible_guard fixnames fixrs
/// fixdefs fixtypes fixwfs]
fn cfix_build_program_fixpoint(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rec_sign : @list.List[(@kernel.VarStatus, @kernel.NamedDecl)],
  possible_guard : @pretyping.PossibleGuard,
  fixnames : @list.List[Lident],
  fixrs : @list.List[@kernel.Relevance],
  fixdefs : @list.List[@kernel.Constr?],
  fixtypes : @list.List[@kernel.Constr],
  fixwfs : @list.List[
    (@kernel.RelDecl, @kernel.Constr, @kernel.Constr, @kernel.Constr)?,
  ],
) -> (
  @list.List[@kernel.Constr?],
  @list.List[@kernel.Constr],
  @list.List[ObligationInfo],
) raise {
  if !fixwfs.iter().all(w => w is None) {
    @lib.CErrors::user_err(
      @lib.str(
        "Well-founded fixpoints not allowed in mutually recursive blocks.",
      ),
    )
  }
  // Get the interesting evars, those that were not instantiated
  let sigma = @pretyping.resolve_typeclasses(
    filter=@pretyping.no_goals,
    fail=true,
    env,
    sigma,
  )
  // Solve remaining evars
  let sigma = @engine.nf_evar_map_undefined(sigma)
  let fixdefs_ = []
  for d in fixdefs {
    fixdefs_.push(cfix_out_def(d))
  }
  let fixdefs = fixdefs_
  // An early check of guardedness before working on the obligations
  {
    let names = fixnames.to_array()
    let rs = fixrs.to_array()
    if names.length() != rs.length() {
      abort("Invalid_argument: List.map2")
    }
    let fixdecls : @kernel.RecDecl = {
      names: Array::makei(names.length(), i => {
        name: Name(names[i].v),
        relevance: rs[i],
      }),
      types: fixtypes.to_array(),
      bodies: fixdefs,
    }
    ignore(@pretyping.esearch_guard(env, sigma, possible_guard, fixdecls))
  }
  let names = fixnames.to_array()
  let types = fixtypes.to_array()
  let defs = []
  let typs = []
  let obls = []
  for i in 0..<names.length() {
    let (d, t, o) = cfix_collect_evars(
      env,
      sigma,
      rec_sign,
      names[i],
      cfix_nth(fixdefs, i, "List.map3"),
      cfix_nth(types, i, "List.map3"),
    )
    defs.push(d)
    typs.push(t)
    obls.push(o)
  }
  (@list.List(defs), @list.List(typs), @list.List(obls))
}

///|
/// [finish_obligations env sigma rec_sign possible_guard poly udecl fix]
fn cfix_finish_obligations(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rec_sign : @list.List[(@kernel.VarStatus, @kernel.NamedDecl)],
  possible_guard : @pretyping.PossibleGuard,
  poly : @engine.PolyFlags,
  udecl : @engine.UniverseDecl,
  fix : CfixData,
) -> (@engine.EvarMap, CfixData, @list.List[ObligationInfo], DeclareHook?) raise {
  match fix {
    {
      fixnames: More(recname, tail=Empty),
      fixdefs: More(body, tail=Empty),
      fixtypes: More(ccl, tail=Empty),
      fixctxs: More(ctx, tail=Empty),
      fiximps: More(imps, tail=Empty),
      fixwfs: More(Some(wf), tail=Empty),
      fixrs,
      ..
    } => {
      // use nf_evar_map_undefined??
      let sigma = @engine.nf_evar_map(sigma)
      let body = match body {
        Some(body) => body
        None => abort("Option.get")
      }
      let (sigma, recname, body, ccl, impls, obls, hook) = cfix_build_wellfounded(
        env, sigma, poly, udecl, recname, ctx, body, ccl, imps, wf,
      )
      let fixrs = fixrs.map(r => @engine.ERelevance::kind(sigma, r))
      (
        sigma,
        {
          ..fix,
          fixnames: @list.List([recname]),
          fixrs,
          fixdefs: @list.List([Some(body)]),
          fixtypes: @list.List([ccl]),
          fiximps: @list.List([impls]),
        },
        @list.List([obls]),
        hook,
      )
    }
    { fixnames, fixrs, fixdefs, fixtypes, fixwfs, .. } => {
      let (fixdefs, fixtypes, obls) = cfix_build_program_fixpoint(
        env, sigma, rec_sign, possible_guard, fixnames, fixrs, fixdefs, fixtypes,
        fixwfs,
      )
      let fixrs = fixrs.map(r => @engine.ERelevance::kind(sigma, r))
      (sigma, { ..fix, fixrs, fixdefs, fixtypes, }, obls, None)
    }
  }
}

///|
/// [finish_regular env sigma use_inference_hook fix]
fn cfix_finish_regular(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  use_inference_hook : Bool,
  fix : CfixData,
) -> (@engine.EvarMap, CfixData, @list.List[ObligationInfo], DeclareHook?) raise {
  let sigma = if use_inference_hook {
    @pretyping.solve_remaining_evars(
      hook=(env, sigma, ev) => Obls::program_inference_hook(env, sigma, ev),
      @pretyping.all_no_fail_flags,
      env,
      sigma,
    )
  } else {
    @pretyping.solve_remaining_evars(@pretyping.all_no_fail_flags, env, sigma)
  }
  (sigma, cfix_ground_fixpoint(env, sigma, fix), @list.List([]), None)
}

///|
/// [ComFixpoint.do_mutually_recursive ?pm ~refine ~sealed ~program_mode
/// ?use_inference_hook ?scope ?clearbody ~kind ?hook ~poly ?typing_flags
/// ?user_warns ?using (rec_order, fixl)]: entry point for the vernacular
/// commands Fixpoint and CoFixpoint; returns the open obligations and the
/// open proof, if any.
/// - [pm]: obligation mode turns unresolved evars into obligations
/// - [refine]: definitions are allowed to have holes
/// - [sealed_]: only allowed when we don't open a proof (because a proof
///   has a terminator which decides sealing)
/// - [program_mode]: a special treatment of subsets and type class
///   inference in pretyping and, for a wf/measure fixpoint, encapsulation
///   under a combinator (in which case it requires [pm])
/// - [use_inference_hook]: try the obligation tactic to solve evars
pub fn do_mutually_recursive(
  pm? : OblState,
  refine~ : Bool,
  sealed_~ : Bool,
  program_mode~ : Bool,
  use_inference_hook~ : Bool = false,
  scope? : @library.DefinitionScope,
  clearbody? : Bool,
  kind~ : @interp.LogicalKind,
  hook? : DeclareHook,
  poly~ : @engine.PolyFlags,
  typing_flags? : @kernel.TypingFlags,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  using_? : SectionSubsetExpr,
  recs : RecursivesExpr,
) -> (OblState?, DeclareProof?) raise {
  let (rec_order, fixl) = recs
  let env = @library.Global::env()
  let env = env.update_typing_flags(typing_flags?)
  let ((env, rec_sign, sigma), (fix, possible_guard, udecl)) = cfix_interp_mutual_definition(
    env,
    program_mode~,
    poly~,
    function_mode=false,
    rec_order,
    fixl,
  )
  cfix_check_recursive(kind~, env, sigma, fix)
  if refine {
    if sealed_ {
      abort("assert (not sealed)")
    }
    let info = DeclareInfo::make(
      scope?,
      clearbody?,
      kind~,
      poly~,
      udecl~,
      hook?,
      typing_flags?,
      user_warns?,
      ntns=fix.fixntns,
    )
    let cinfo = cfix_build_recthms(fix)
    let possible_guard = (possible_guard, fix.fixrs)
    let sigma = if poly.univ_poly() {
      sigma
    } else {
      sigma.fix_undefined_variables()
    }
    let lemma = DeclareProof::start_mutual_definitions_refine(
      info~,
      cinfo~,
      bodies=fix.fixdefs,
      possible_guard~,
      using_?,
      sigma,
    )
    return (None, Some(lemma))
  }
  // Instantiate evars and check all are resolved
  let sigma = @pretyping.solve_unif_constraints_with_heuristics(env, sigma)
  let sigma = sigma.minimize_universes(poly~)
  let (sigma, fix, obls, wf_hook) = match pm {
    Some(_) =>
      cfix_finish_obligations(
        env, sigma, rec_sign, possible_guard, poly, udecl, fix,
      )
    None => cfix_finish_regular(env, sigma, use_inference_hook, fix)
  }
  let { fixdefs: bodies, fixrs, fixtypes, fixwfs, .. } = fix
  // Combine the internal well-founded/obligation hook with any external
  // one.
  let hook = match (wf_hook, hook) {
    (None, h) | (h, None) => h
    (Some(h1), Some(h2)) => Some(DeclareHook::seq(h1, h2))
  }
  let info = DeclareInfo::make(
    scope?,
    clearbody?,
    kind~,
    poly~,
    udecl~,
    hook?,
    typing_flags?,
    user_warns?,
    ntns=fix.fixntns,
  )
  let cinfo = cfix_build_recthms(fix)
  match pm {
    Some(pm) => {
      // Program Fixpoint struct
      let bodies = bodies.map(b => {
        match b {
          Some(b) => b
          None => abort("Option.get")
        }
      })
      sigma.check_univ_decl_early(
        poly~,
        with_obls=true,
        udecl,
        bodies.concat(fixtypes).to_array(),
      )
      let sigma = if poly.univ_poly() {
        sigma
      } else {
        sigma.fix_undefined_variables()
      }
      DeclareInternal::export_side_effects(sigma.eval_side_effects())
      let uctx = sigma.ustate()
      match (fixwfs, bodies, cinfo, obls) {
        (
          More(Some(_), tail=Empty),
          More(body, tail=Empty),
          More(cinfo, tail=Empty),
          More(obls, tail=Empty),
        ) => {
          // Program Fixpoint wf/measure
          let pm = Obls::add_definition(
            pm~,
            cinfo~,
            info~,
            opaque_=sealed_,
            body~,
            uctx~,
            using_?,
            obls,
          )
          (Some(pm), None)
        }
        _ => {
          let possible_guard = (possible_guard, fixrs)
          (
            Some(
              Obls::add_mutual_definitions(
                pm~,
                cinfo~,
                info~,
                opaque_=sealed_,
                uctx~,
                bodies~,
                possible_guard~,
                using_?,
                obls,
              ),
            ),
            None,
          )
        }
      }
    }
    None => {
      let all_bodies = []
      let mut all_defined = true
      for b in bodies {
        match b {
          Some(b) => all_bodies.push(b)
          None => {
            all_defined = false
            break
          }
        }
      }
      if all_defined {
        let bodies = @list.List(all_bodies)
        let uctx = sigma.ustate()
        let eff = sigma.eval_side_effects()
        // All bodies are defined
        let possible_guard = (possible_guard, fixrs)
        let _ : @list.List[@kernel.GlobRef] = declare_mutual_definitions(
          cinfo~,
          info~,
          opaque_=sealed_,
          eff~,
          uctx~,
          possible_guard~,
          bodies~,
          using_?,
        )
        (None, None)
      } else {
        // At least one undefined body
        if sealed_ {
          abort("assert (not sealed)")
        }
        let defined = bodies.filter_map(b => b)
        sigma.check_univ_decl_early(
          poly~,
          with_obls=false,
          udecl,
          defined.concat(fixtypes).to_array(),
        )
        let possible_guard = (possible_guard, fixrs)
        let sigma = if poly.univ_poly() {
          sigma
        } else {
          sigma.fix_undefined_variables()
        }
        let lemma = DeclareProof::start_mutual_definitions(
          info~,
          cinfo~,
          bodies~,
          possible_guard~,
          using_?,
          sigma,
        )
        (None, Some(lemma))
      }
    }
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(cfix_warn_non_full_mutual)
  @clib.keep_alive(cfix_warn_non_recursive)
}
