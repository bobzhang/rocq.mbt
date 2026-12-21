// Port of vernac/declare.ml, third part: the Program declarations (module
// [Obls_]: obligations, [ProgramDecl], the obligation state [OblState] and
// the declaration of obligations and programs). See declare.mbt for the
// names and deviations.

///|
/// [progress]
priv enum DclProgress {
  DclRemain
  DclDependent
  DclDefined
}

///|
/// ['a obligation_body] (with ['a = pconstant])
pub(all) enum DclObligationBody {
  DefinedObl(@kernel.Constant, @kernel.Instance)
  TermObl(@kernel.Constr)
}

///|
/// [Obligation.t]
pub struct DclObligation {
  obl_name : String
  obl_type : @kernel.Constr
  obl_location : (@lib.Loc?, @engine.EvarKind)
  obl_body : DclObligationBody?
  obl_status : (Bool, @engine.ObligationDefinitionStatus)
  obl_deps : @sorted_set.SortedSet[Int32]
  obl_tac : @engine.Tactic[Unit]?
}

///|
/// [Obligation.set_type ~typ obl]
fn dcl_obligation_set_type(
  typ~ : @kernel.Constr,
  obl : DclObligation,
) -> DclObligation {
  { ..obl, obl_type: typ, }
}

///|
/// [obligations]
pub struct DclObligations {
  obls : Array[DclObligation]
  remaining : Int32
}

///|
/// [fixpoint_kind]
pub(all) enum OblsFixpointKind {
  IsFixpoint(@list.List[Lident?])
  IsCoFixpoint
}

///|
/// [ProgramDecl.t] (with ['a = prg_hook]): a program with its obligations.
pub struct ProgramDecl {
  prg_cinfo : CInfo[@kernel.Constr]
  prg_info : DeclareInfo
  prg_using : SectionSubsetExpr?
  prg_opaque : Bool
  prg_hook : DeclareHookG[OblState]?
  prg_body : @kernel.Constr
  prg_uctx : @engine.UState
  prg_obligations : DclObligations
  prg_deps : @list.List[String]
  /// None = not recursive
  prg_possible_guard : (@pretyping.PossibleGuard, @list.List[@kernel.Relevance])?
  prg_reduce : (@kernel.Constr) -> @kernel.Constr raise
}

///|
/// [ProgramDecl.make ~info ~cinfo ~opaque ~reduce ~deps ~uctx ~body
/// ~possible_guard ?obl_hook ?using obls]
pub fn ProgramDecl::make(
  info~ : DeclareInfo,
  cinfo~ : CInfo[@kernel.Constr],
  opaque_~ : Bool,
  reduce~ : (@kernel.Constr) -> @kernel.Constr raise,
  deps~ : @list.List[String],
  uctx~ : @engine.UState,
  body~ : @kernel.Constr?,
  possible_guard~ : (@pretyping.PossibleGuard, @list.List[@kernel.Relevance])?,
  obl_hook? : DeclareHookG[OblState],
  using_? : SectionSubsetExpr,
  obls : ObligationInfo,
) -> ProgramDecl raise {
  let (obls_, body) = match body {
    None => {
      if obls.length() != 0 {
        abort("Assertion failed: Declare.ProgramDecl.make")
      }
      let n = @engine.add_suffix(cinfo.name, "_obligation")
      (
        [
          {
            obl_name: n,
            obl_body: None,
            obl_location: (None, InternalHole),
            obl_type: cinfo.typ,
            obl_status: (false, Expand),
            obl_deps: @sorted_set.SortedSet::empty(),
            obl_tac: None,
          },
        ],
        @kernel.Constr::Var(n),
      )
    }
    Some(b) =>
      (
        obls.map(o => {
          let (n, t, l, o, d, tac) = o
          {
            obl_name: n,
            obl_body: None,
            obl_location: l,
            obl_type: t,
            obl_status: o,
            obl_deps: d,
            obl_tac: tac,
          }
        }),
        b,
      )
  }
  let (prg_uctx, cinfo, body, obls_) = {
    let poly = info.poly
    if poly.univ_poly() {
      (uctx, cinfo, body, obls_)
    } else {
      // declare global univs of the main constant before we do obligations
      let uctx = uctx.collapse_sort_variables(
        only_above_prop=!poly.collapse_sort_variables(),
      )
      let univs = uctx.univ_entry(poly~)
      let (ctx, subst) = match univs.0 {
        MonomorphicEntry(ctx, subst) => (ctx, subst)
        PolymorphicEntry(_) =>
          abort("Assertion failed: Declare.ProgramDecl.make")
      }
      @library.Global::push_context_set(ctx)
      let cst = @kernel.KerPair::make2(@library.Lib::current_mp(), cinfo.name)
      declare_univ_binders(ConstRef(cst), univs)
      // the unification levels are now global ones
      let glob = (c : @kernel.Constr) => {
        @kernel.subst_univs_level_constr(
          @kernel.SortLevelSubst::make(@sorted_map.SortedMap::empty(), subst),
          c,
        )
      }
      let cinfo = { ..cinfo, typ: glob(cinfo.typ), }
      let obls_ = obls_.map(obl => { ..obl, obl_type: glob(obl.obl_type), })
      (
        @engine.ustate_internal_reboot(subst~, @library.Global::env(), uctx),
        cinfo,
        glob(body),
        obls_,
      )
    }
  }
  {
    prg_cinfo: { ..cinfo, typ: reduce(cinfo.typ), },
    prg_info: info,
    prg_using: using_,
    prg_hook: obl_hook,
    prg_opaque: opaque_,
    prg_body: body,
    prg_uctx,
    prg_obligations: { obls: obls_, remaining: obls_.length(), },
    prg_deps: deps,
    prg_possible_guard: possible_guard,
    prg_reduce: reduce,
  }
}

///|
/// [ProgramDecl.show prg]
pub fn ProgramDecl::show(prg : ProgramDecl) -> @lib.Pp raise {
  let name = prg.prg_cinfo.name
  let typ = prg.prg_cinfo.typ
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  // OCaml evaluates the right operand of [++] first
  let pb = @printing.pr_constr_env(env, sigma, prg.prg_body)
  let pt = @printing.pr_constr_env(env, sigma, typ)
  @lib.str(name) +
  @lib.spc() +
  @lib.str(":") +
  @lib.spc() +
  pt +
  @lib.spc() +
  @lib.str(":=") +
  @lib.fnl() +
  pb
}

///|
/// [ProgramDecl.Internal.get_name]
pub fn ProgramDecl::get_name(prg : ProgramDecl) -> String {
  prg.prg_cinfo.name
}

///|
/// [ProgramDecl.Internal.get_uctx]
pub fn ProgramDecl::get_uctx(prg : ProgramDecl) -> @engine.UState {
  prg.prg_uctx
}

///|
/// [ProgramDecl.Internal.set_uctx ~uctx prg]
pub fn ProgramDecl::set_uctx(
  uctx~ : @engine.UState,
  prg : ProgramDecl,
) -> ProgramDecl {
  { ..prg, prg_uctx: uctx, }
}

///|
/// [ProgramDecl.Internal.get_poly]
pub fn ProgramDecl::get_poly(prg : ProgramDecl) -> @engine.PolyFlags {
  prg.prg_info.poly
}

///|
/// [ProgramDecl.Internal.get_obligations]
pub fn ProgramDecl::get_obligations(prg : ProgramDecl) -> DclObligations {
  prg.prg_obligations
}

///|
/// [ProgramDecl.Internal.get_using]
pub fn ProgramDecl::get_using(prg : ProgramDecl) -> SectionSubsetExpr? {
  prg.prg_using
}

// Saving an obligation -----------------------------------------------------

///|
/// [it_mkLambda_or_LetIn_or_clean t ctx]
fn dcl_it_mk_lambda_or_letin_or_clean(
  t : @kernel.Constr,
  ctx : @kernel.RelContext,
) -> @kernel.Constr {
  let mut t = t
  for decl in ctx.decls {
    t = if decl.is_local_assum() {
      @engine.mk_lambda_or_letin(decl, t)
    } else if @kernel.noccurn(1, t) {
      @kernel.subst1(@kernel.mk_prop, t)
    } else {
      @engine.mk_lambda_or_letin(decl, t)
    }
  }
  t
}

///|
/// [Term.decompose_lambda_decls]
fn dcl_decompose_lambda_decls(
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) {
  let mut l = @kernel.empty_rel_context
  let mut c = c
  while true {
    match c {
      Lambda(x, t, c2) => {
        l = l.push(LocalAssum(x, t))
        c = c2
      }
      LetIn(x, b, t, c2) => {
        l = l.push(LocalDef(x, b, t))
        c = c2
      }
      Cast(c2, _, _) => c = c2
      _ => break
    }
  }
  (l, c)
}

///|
/// [decompose_lam_prod c ty]
fn dcl_decompose_lam_prod(
  c : @kernel.Constr,
  ty : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr, @kernel.Constr) {
  let mut ctx = @kernel.empty_rel_context
  let mut c = c
  let mut ty = ty
  while true {
    match (c, ty) {
      (LetIn(x, b, t, c2), LetIn(_, b2, t2, ty2)) if @kernel.eq_constr(b, b2) &&
        @kernel.eq_constr(t, t2) => {
        ctx = ctx.push(LocalDef(x, b2, t2))
        c = c2
        ty = ty2
      }
      (_, LetIn(x2, b2, t2, ty2)) => {
        ctx = ctx.push(LocalDef(x2, b2, t2))
        c = @kernel.lift(1, c)
        ty = ty2
      }
      (LetIn(x, b, t, c2), _) => {
        ctx = ctx.push(LocalDef(x, b, t))
        c = c2
        ty = @kernel.lift(1, ty)
      }
      // By invariant, must be convertible
      (Lambda(x, _, t), Prod(_, b2, t2)) => {
        ctx = ctx.push(LocalAssum(x, b2))
        c = t
        ty = t2
      }
      (Cast(c2, _, _), _) => c = c2
      _ => break
    }
  }
  (ctx, c, ty)
}

///|
/// [shrink_body c ty]
fn dcl_shrink_body(
  c : @kernel.Constr,
  ty : @kernel.Constr?,
) -> (
  @kernel.RelContext,
  @kernel.Constr,
  @kernel.Constr?,
  Array[@kernel.Constr],
) {
  let (ctx, b, ty) = match ty {
    None => {
      let (ctx, b) = dcl_decompose_lambda_decls(c)
      (ctx, b, None)
    }
    Some(ty) => {
      let (ctx, b, ty) = dcl_decompose_lam_prod(c, ty)
      (ctx, b, Some(ty))
    }
  }
  let mut b = b
  let mut ty = ty
  let mut i = 1
  let mut args : @list.List[@kernel.Constr] = @list.List([])
  for decl in ctx.decls {
    let ty_noccurn = match ty {
      None => true
      Some(t) => @kernel.noccurn(1, t)
    }
    if @kernel.noccurn(1, b) && ty_noccurn {
      b = @kernel.subst1(@kernel.mk_prop, b)
      ty = ty.map(t => @kernel.subst1(@kernel.mk_prop, t))
      i = i + 1
    } else {
      if decl.is_local_assum() {
        args = args.prepend(@kernel.Constr::Rel(i))
      }
      b = @engine.mk_lambda_or_letin(decl, b)
      ty = ty.map(t => @engine.mk_prod_or_letin(decl, t))
      i = i + 1
    }
  }
  (ctx, b, ty, args.to_array())
}

///|
/// [universes_of_decl body typ]
fn dcl_universes_of_decl(
  body : @kernel.Constr,
  typ : @kernel.Constr?,
) -> @sorted_set.SortedSet[@kernel.Level] {
  let univs_typ = match typ {
    None => @sorted_set.SortedSet::empty()
    Some(ty) => dcl_universes_of_constr(ty)
  }
  let univs_body = dcl_universes_of_constr(body)
  univs_body.union(univs_typ)
}

///|
fn dcl_update_global_obligation_uctx(
  prg : ProgramDecl,
  uctx : @engine.UState,
  univs : @engine.NamedUniversesEntry,
) -> ProgramDecl raise {
  let uctx = if prg.prg_info.poly.univ_poly() {
    // Accumulate the polymorphic constraints. [uctx] does not necessarily
    // extend the universe state of the program, e.g. an admitted obligation
    // is declared with a state restricted to its type; its fresh levels come
    // from the supply of the program, so the union cannot identify
    // unrelated levels
    prg.prg_uctx.merge(uctx)
  } else {
    // The monomorphic universe context of the main constant has been
    // declared by the first obligation; it is now in the global env and we
    // now remove it for the further declarations
    let subst = match univs.0 {
      MonomorphicEntry(_, subst) => subst
      PolymorphicEntry(_) =>
        abort("Assertion failed: Declare.update_global_obligation_uctx")
    }
    @engine.ustate_internal_reboot(subst~, @library.Global::env(), uctx)
  }
  ProgramDecl::set_uctx(uctx~, prg)
}

///|
fn dcl_declare_obligation(
  prg : ProgramDecl,
  obl : DclObligation,
  uctx~ : @engine.UState,
  types~ : @kernel.Constr?,
  body~ : @kernel.Constr,
) -> (ProgramDecl, DclObligation, @list.List[@kernel.GlobRef]) raise {
  let body = (prg.prg_reduce)(body)
  let types = match types {
    None => None
    Some(t) => Some((prg.prg_reduce)(t))
  }
  match obl.obl_status {
    (_, Expand) => {
      // the obligation was solved from the universe state of the program,
      // which [uctx] extends
      let prg = ProgramDecl::set_uctx(uctx~, prg)
      (prg, { ..obl, obl_body: Some(TermObl(body)), }, @list.List([]))
    }
    (force, Define(opaque_)) => {
      let opaque_ = !force && opaque_
      let poly = prg.prg_info.poly
      let (ctx, body, ty, args) = if !poly.univ_poly() {
        dcl_shrink_body(body, types)
      } else {
        (@kernel.empty_rel_context, body, types, [])
      }
      let uctx2 = uctx.restrict(dcl_universes_of_decl(body, types)) // [types], not the shrunk [ty], as upstream
      let univs = uctx2.univ_entry(poly~)
      let inst = dcl_instance_of_univs(univs)
      let ce = definition_entry(types?=ty, opaque_~, univs~, body)
      // ppedrot: seems legit to have obligations as local
      let constant = declare_constant(
        loc?=dcl_fallback_loc(warn=false, obl.obl_name, None),
        name=obl.obl_name,
        typing_flags?=prg.prg_info.typing_flags,
        local_=ImportNeedQualified,
        kind=IsProof(Property),
        DefinitionEntry(ce),
      )
      definition_message(obl.obl_name)
      let prg = dcl_update_global_obligation_uctx(prg, uctx, univs)
      let body : DclObligationBody = if poly.univ_poly() {
        DefinedObl(constant, inst)
      } else {
        let const_ = @kernel.Constr::Const(constant, inst)
        // the unification levels of the obligation are now global ones
        let subst = match univs.0 {
          MonomorphicEntry(_, subst) => subst
          PolymorphicEntry(_) =>
            abort("Assertion failed: Declare.declare_obligation")
        }
        let body = dcl_it_mk_lambda_or_letin_or_clean(
          @kernel.mk_app(const_, args),
          ctx,
        )
        TermObl(
          @kernel.subst_univs_level_constr(
            @kernel.SortLevelSubst::make(@sorted_map.SortedMap::empty(), subst),
            body,
          ),
        )
      }
      (prg, { ..obl, obl_body: Some(body), }, @list.List([ConstRef(constant)]))
    }
  }
}

// Updating the obligation meta-info on close ---------------------------------

///|
fn dcl_not_transp_msg() -> @lib.Pp {
  @lib.str("Obligation should be transparent but was declared opaque.") +
  @lib.spc() +
  @lib.str("Use 'Defined' instead.")
}

///|
fn[A] dcl_err_not_transp() -> A raise {
  @lib.CErrors::user_err(dcl_not_transp_msg())
}

// State ------------------------------------------------------------------------

///|
/// [OblState.t] (= [Obls_.State.t]): the programs with pending obligations.
struct OblState {
  map : @sorted_map.SortedMap[String, ProgramDecl]
}

///|
/// [OblState.empty]
pub fn OblState::empty() -> OblState {
  { map: @sorted_map.SortedMap::empty(), }
}

///|
fn dcl_call_prg_hook(
  prg : ProgramDecl,
  x : DeclareHookS,
  pm : OblState,
) -> OblState raise {
  DeclareHookG::call_g(hook?=prg.prg_hook, x, pm)
}

///|
fn dcl_state_pending(
  pm : OblState,
) -> @sorted_map.SortedMap[String, ProgramDecl] {
  let mut res : @sorted_map.SortedMap[String, ProgramDecl] = @sorted_map.SortedMap::empty()
  for k, v in pm.map {
    if v.prg_obligations.remaining > 0 {
      res = res.insert(k, v)
    }
  }
  res
}

///|
fn dcl_state_num_pending(pm : OblState) -> Int32 {
  dcl_state_pending(pm).length()
}

///|
fn dcl_state_first_pending(pm : OblState) -> ProgramDecl? {
  // [ProgMap.choose_opt]: the binding of the smallest key in [Id.compare]
  // order
  let b = @kernel.id_map_bindings(dcl_state_pending(pm))
  if b.length() == 0 {
    None
  } else {
    Some(b[0].1)
  }
}

///|
fn dcl_state_get_unique_open_prog(
  pm : OblState,
  name : String?,
) -> Result[ProgramDecl, @list.List[String]] {
  match name {
    Some(n) =>
      match pm.map.get(n) {
        Some(p) => Ok(p)
        None => Err(@list.List([]))
      }
    None => {
      let n = dcl_state_num_pending(pm)
      match n {
        0 => Err(@list.List([]))
        1 =>
          match dcl_state_first_pending(pm) {
            Some(p) => Ok(p)
            None => Err(@list.List([]))
          }
        _ => {
          let keys : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
          let mut keys = keys
          for k, _ in pm.map {
            keys = keys.insert(k)
          }
          Err(@list.List(@kernel.id_set_elements(keys)))
        }
      }
    }
  }
}

///|
fn dcl_state_add(t : OblState, key : String, prg : ProgramDecl) -> OblState {
  { map: t.map.insert(key, prg), }
}

///|
/// [State.fold t ~f ~init] (in [Id.compare] order of the keys)
fn[A] dcl_state_fold(
  t : OblState,
  f~ : (String, ProgramDecl, A) -> A raise,
  init~ : A,
) -> A raise {
  let mut acc = init
  for kv in @kernel.id_map_bindings(t.map) {
    acc = f(kv.0, kv.1, acc)
  }
  acc
}

///|
fn dcl_state_all(pm : OblState) -> @list.List[ProgramDecl] {
  @list.List(@kernel.id_map_bindings(pm.map).map(kv => kv.1))
}

///|
fn dcl_state_find(m : OblState, t : String) -> ProgramDecl? {
  m.map.get(t)
}

///|
/// [OblState.View.Obl.t]
pub struct OblStateViewObl {
  name : String
  loc : @lib.Loc?
  status : (Bool, @engine.ObligationDefinitionStatus)
  solved : Bool
}

///|
/// [OblState.View.t]
pub struct OblStateView {
  opaque_ : Bool
  remaining : Int32
  obligations : Array[OblStateViewObl]
}

///|
fn dcl_view_obl_make(o : DclObligation) -> OblStateViewObl {
  {
    name: o.obl_name,
    loc: o.obl_location.0,
    status: o.obl_status,
    solved: o.obl_body is Some(_),
  }
}

///|
fn dcl_view_make(prg : ProgramDecl) -> OblStateView {
  {
    opaque_: prg.prg_opaque,
    remaining: prg.prg_obligations.remaining,
    obligations: prg.prg_obligations.obls.map(dcl_view_obl_make),
  }
}

///|
/// [OblState.view s]
pub fn OblState::view(
  s : OblState,
) -> @sorted_map.SortedMap[String, OblStateView] {
  let mut res : @sorted_map.SortedMap[String, OblStateView] = @sorted_map.SortedMap::empty()
  for k, v in s.map {
    res = res.insert(k, dcl_view_make(v))
  }
  res
}

///|
/// [map_non_empty_keys is_empty m]: in the order of [ProgMap.fold]
/// prepending, i.e. decreasing [Id.compare] order.
fn dcl_map_non_empty_keys(
  is_empty : (ProgramDecl) -> Bool,
  m : OblState,
) -> @list.List[String] {
  let mut l : @list.List[String] = @list.List([])
  for kv in @kernel.id_map_bindings(m.map) {
    if !is_empty(kv.1) {
      l = l.prepend(kv.0)
    }
  }
  l
}

///|
fn dcl_check_solved_obligations(
  is_empty : (ProgramDecl) -> Bool,
  pm~ : OblState,
  what_for~ : @lib.Pp,
) -> Unit raise {
  if !pm.map.is_empty() {
    let keys = dcl_map_non_empty_keys(is_empty, pm)
    let have_string = if keys.length() == 1 { " has " } else { " have " }
    @lib.CErrors::user_err(
      @lib.str("Unsolved obligations when closing ") +
      what_for +
      @lib.str(":") +
      @lib.spc() +
      @lib.prlist_with_sep(@lib.spc, x => @lib.str(x), keys) +
      @lib.str(have_string) +
      @lib.str("unsolved obligations."),
    )
  }
}

///|
fn dcl_map_replace(k : String, v : ProgramDecl, m : OblState) -> OblState {
  { map: m.map.remove(k).insert(k, v), }
}

///|
fn dcl_progmap_remove(pm : OblState, prg : ProgramDecl) -> OblState {
  { map: pm.map.remove(prg.prg_cinfo.name), }
}

///|
fn dcl_progmap_replace(prg2 : ProgramDecl, pm : OblState) -> OblState {
  dcl_map_replace(prg2.prg_cinfo.name, prg2, pm)
}

///|
fn dcl_obligations_solved(prg : ProgramDecl) -> Bool {
  prg.prg_obligations.remaining == 0
}

///|
fn dcl_obligations_message(rem : Int32) -> Unit {
  let s = (if rem > 0 { rem.to_string() } else { "No more" }) +
    " " +
    @clib.CString::plural(rem, "obligation") +
    " remaining"
  dcl_msg_info_if_verbose(@lib.str(s))
}

///|
fn dcl_get_obligation_body(
  expand : Bool,
  obl : DclObligation,
) -> @kernel.Constr? raise {
  match obl.obl_body {
    None => None
    Some(c) =>
      if expand && obl.obl_status.1 is Expand {
        match c {
          DefinedObl(kn, u) =>
            Some(@library.Global::env().constant_value_in(kn, u))
          TermObl(c) => Some(c)
        }
      } else {
        match c {
          DefinedObl(kn, u) => Some(Const(kn, u))
          TermObl(c) => Some(c)
        }
      }
  }
}

///|
fn dcl_obl_substitution(
  expand : Bool,
  obls : Array[DclObligation],
  deps : @sorted_set.SortedSet[Int32],
) -> @list.List[(String, (@kernel.Constr, @kernel.Constr))] raise {
  let mut acc : @list.List[(String, (@kernel.Constr, @kernel.Constr))] = @list.List([],
  )
  for x in deps {
    let xobl = obls[x]
    match dcl_get_obligation_body(expand, xobl) {
      None => ()
      Some(oblb) => acc = acc.prepend((xobl.obl_name, (xobl.obl_type, oblb)))
    }
  }
  acc
}

///|
fn dcl_intset_to(n : Int32) -> @sorted_set.SortedSet[Int32] {
  let mut s : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::empty()
  for i in 0..<=n {
    s = s.insert(i)
  }
  s
}

///|
fn dcl_obligation_substitution(
  expand : Bool,
  prg : ProgramDecl,
) -> @list.List[(String, (@kernel.Constr, @kernel.Constr))] raise {
  let obls = prg.prg_obligations.obls
  let ints = dcl_intset_to(obls.length() - 1)
  dcl_obl_substitution(expand, obls, ints)
}

///|
fn dcl_subst_prog(
  subst : @list.List[(String, (@kernel.Constr, @kernel.Constr))],
  prg : ProgramDecl,
) -> (@kernel.Constr, @kernel.Constr) {
  let subst2 = subst.map(x => (x.0, x.1.1))
  (
    dcl_replace_vars(subst2, prg.prg_body),
    dcl_replace_vars(subst2, prg.prg_cinfo.typ),
  )
}

///|
/// [Obls_.declare_definition ~pm prg]
fn dcl_obls_declare_definition(
  pm~ : OblState,
  prg : ProgramDecl,
) -> (OblState, @kernel.GlobRef) raise {
  let varsubst = dcl_obligation_substitution(true, prg)
  let sigma = @engine.EvarMap::from_ustate(prg.prg_uctx)
  let (body, types) = dcl_subst_prog(varsubst, prg)
  let cinfo = dcl_cinfo_with_typ(prg.prg_cinfo, Some(types))
  let info = prg.prg_info
  let opaque_ = prg.prg_opaque
  let using_ = prg.prg_using
  let obls = varsubst.map(x => (x.0, x.1.1))
  // XXX: This is doing normalization twice
  let (kn, uctx, _) = dcl_declare_definition(
    cinfo~,
    info~,
    obls~,
    body~,
    opaque_~,
    using_?,
    sigma,
  )
  // XXX: We call the obligation hook here, by consistency with the previous
  // imperative behaviour, however I'm not sure this is right
  let pm = dcl_call_prg_hook(
    prg,
    { uctx, obls, scope: prg.prg_info.scope, dref: kn, },
    pm,
  )
  let pm = dcl_progmap_remove(pm, prg)
  (pm, kn)
}

///|
/// [Obls_.declare_mutual_definitions ~pm l]
fn dcl_obls_declare_mutual_definitions(
  pm~ : OblState,
  l : @list.List[ProgramDecl],
) -> (OblState, @kernel.GlobRef) raise {
  let first = match l.head() {
    Some(f) => f
    None => abort("List.hd")
  }
  let defobl = (x : ProgramDecl) => {
    let oblsubst = dcl_obligation_substitution(true, x)
    let (subs, typ) = dcl_subst_prog(oblsubst, x)
    let sigma = @engine.EvarMap::from_ustate(x.prg_uctx)
    let term = @engine.to_constr(sigma, subs)
    let typ = @engine.to_constr(sigma, typ)
    // OCaml evaluates the components of the triple right to left
    let rtyp = (x.prg_reduce)(typ)
    let rterm = (x.prg_reduce)(term)
    let def = (rterm, rtyp, x.prg_cinfo.impargs)
    let oblsubst = oblsubst.map(y => (y.0, y.1.1))
    (def, oblsubst)
  }
  let defs : Array[(@kernel.Constr, @kernel.Constr, @interp.ManualImplicits)] = []
  let obls : Array[(String, @kernel.Constr)] = []
  for x in l {
    let (def, oblsubst) = defobl(x)
    defs.push(def)
    for o in oblsubst {
      obls.push(o)
    }
  }
  let obls = @list.List(obls)
  if defs.length() != first.prg_deps.length() {
    abort("List.map2: lists of different lengths")
  }
  let fixitems : Array[CInfo[@kernel.Constr]] = []
  for i, name in first.prg_deps {
    let (_, typ, impargs) = defs[i]
    let loc = dcl_fallback_loc(warn=false, name, None)
    fixitems.push(CInfo::make(loc?, name~, typ~, impargs~))
  }
  let fixdefs = @list.List(defs.map(d => d.0))
  let possible_guard = match first.prg_possible_guard {
    Some(pg) => pg
    None => abort("Option.get")
  }
  // Declare the recursive definitions
  let (kns, uctx) = dcl_declare_mutual_definitions_gen(
    info=first.prg_info,
    eff=@engine.empty_side_effects, // FIXME?
    uctx=first.prg_uctx,
    bodies=fixdefs,
    possible_guard~,
    opaque_=first.prg_opaque,
    cinfo=@list.List(fixitems),
    using_?=first.prg_using,
  )
  // Only for the first constant
  let dref = match kns.head() {
    Some(d) => d
    None => abort("List.hd")
  }
  let scope = first.prg_info.scope
  let s_hook : DeclareHookS = { uctx, obls, scope, dref, }
  DeclareHook::call(hook?=first.prg_info.hook, s_hook)
  // XXX: We call the obligation hook here, by consistency with the previous
  // imperative behaviour, however I'm not sure this is right
  let mut pm = dcl_call_prg_hook(first, s_hook, pm)
  for prg in l {
    pm = dcl_progmap_remove(pm, prg)
  }
  (pm, dref)
}

///|
fn dcl_update_obls(
  pm~ : OblState,
  prg : ProgramDecl,
  obls : Array[DclObligation],
  rem : Int32,
) -> (OblState, DclProgress) raise {
  let prg_obligations : DclObligations = { obls, remaining: rem, }
  let prg2 = { ..prg, prg_obligations, }
  let pm = dcl_progmap_replace(prg2, pm)
  dcl_obligations_message(rem)
  if rem > 0 {
    (pm, DclRemain)
  } else {
    match prg2.prg_deps {
      Empty => {
        let (pm, _kn) = dcl_obls_declare_definition(pm~, prg2)
        (pm, DclDefined)
      }
      _ => {
        let progs : Array[ProgramDecl] = []
        for x in prg2.prg_deps {
          match pm.map.get(x) {
            Some(p) => progs.push(p)
            None => raise @library.NotFound
          }
        }
        if progs.iter().all(dcl_obligations_solved) {
          let (pm, _kn) = dcl_obls_declare_mutual_definitions(
            pm~,
            @list.List(progs),
          )
          (pm, DclDefined)
        } else {
          (pm, DclDependent)
        }
      }
    }
  }
}

///|
fn dcl_dependencies(
  obls : Array[DclObligation],
  n : Int32,
) -> @sorted_set.SortedSet[Int32] {
  let mut res : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::empty()
  for i, obl in obls {
    if i != n && obl.obl_deps.contains(n) {
      res = res.insert(i)
    }
  }
  res
}

///|
/// [obligation_resolver]
pub type DclObligationResolver = (
  OblState,
  String?,
  @sorted_set.SortedSet[Int32],
  @engine.Tactic[Unit]?,
) -> OblState raise

///|
fn dcl_update_program_decl_on_defined(
  pm~ : OblState,
  prg : ProgramDecl,
  obls : Array[DclObligation],
  num : Int32,
  obl : DclObligation,
  rem : Int32,
  auto~ : DclObligationResolver,
) -> OblState raise {
  let obls = obls.copy()
  obls[num] = obl
  let (pm, _progress) = dcl_update_obls(pm~, prg, obls, rem - 1)
  if rem - 1 > 0 {
    let deps = dcl_dependencies(obls, num)
    if !deps.is_empty() {
      auto(pm, Some(prg.prg_cinfo.name), deps, None)
    } else {
      pm
    }
  } else {
    pm
  }
}

///|
/// [obl_check_final]
pub(all) enum DclOblCheckFinal {
  AllFinal
  SpecificFinal(String)
}

///|
/// [obligation_qed_info]
pub struct DclObligationQedInfo {
  name : String
  num : Int32
  auto : DclObligationResolver
  check_final : DclOblCheckFinal?
}

///|
fn[A] dcl_not_final_obligation(n : DclOblCheckFinal) -> A raise {
  let msg = match n {
    AllFinal => @lib.str("This obligation is not final.")
    SpecificFinal(n) =>
      @lib.str("This obligation is not final for program ") +
      @lib.str(n) +
      @lib.str(".")
  }
  @lib.CErrors::user_err(msg)
}

///|
fn dcl_do_check_final(
  pm~ : OblState,
  check_final : DclOblCheckFinal?,
) -> Unit raise {
  match check_final {
    None => ()
    Some(check_final) => {
      let final_ = match check_final {
        AllFinal =>
          match dcl_state_first_pending(pm) {
            Some(_) => false
            None => true
          }
        SpecificFinal(n) =>
          match dcl_state_get_unique_open_prog(pm, Some(n)) {
            Err(_) => true
            Ok(_) => false
          }
      }
      if !final_ {
        dcl_not_final_obligation(check_final)
      }
    }
  }
}

///|
fn dcl_obligation_terminator(
  pm~ : OblState,
  entry~ : ProofEntry,
  eff~ : DclSideEff,
  uctx~ : @engine.UState,
  oinfo~ : DclObligationQedInfo,
) -> (OblState, @list.List[@kernel.GlobRef]) raise {
  let { name, num, auto, check_final, } = oinfo
  let env = @library.Global::env()
  let ty = entry.proof_entry_type
  let (body, opaque_) = dcl_force_entry_body(entry)
  let (body, eff) = match opaque_ {
    DclTransparent => ((body, @kernel.empty_context_set), eff)
    DclOpaque(uctx, eff) => ((body, uctx), eff)
  }
  // TODO: we always inline effects here, maybe we could export them when
  // transparent?
  let (body, uctx) = dcl_inline_private_constants(uctx~, env, (body, eff))
  let sigma = @engine.EvarMap::from_ustate(uctx)
  @pretyping.control_only_guard(@library.Global::env(), sigma, body)
  // Declare the obligation ourselves and drop the hook
  let prg = match dcl_state_find(pm, name) {
    Some(p) => p
    None => abort("Option.get")
  }
  let { obls, remaining: rem, } = prg.prg_obligations
  let obl = obls[num]
  let status : @engine.ObligationDefinitionStatus = match
    (obl.obl_status, dcl_get_opacity(entry)) {
    ((_, Expand), true) => dcl_err_not_transp()
    ((true, _), true) => dcl_err_not_transp()
    ((false, _), true) => Define(true)
    ((_, Define(true)), false) => Define(false)
    ((_, status), false) => status
  }
  let obl = { ..obl, obl_status: (false, status), }
  let (prg, obl, cst) = dcl_declare_obligation(prg, obl, body~, types=ty, uctx~)
  let pm = dcl_update_program_decl_on_defined(
    pm~,
    prg,
    obls,
    num,
    obl,
    rem,
    auto~,
  )
  dcl_do_check_final(pm~, check_final)
  (pm, cst)
}

///|
/// Similar to the terminator but for the admitted path; this assumes the
/// admitted constant was already declared.
///
/// FIXME: There is duplication of this code with obligation_terminator and
/// Obligations.admit_obligations
fn dcl_obligation_admitted_terminator(
  pm~ : OblState,
  typ : @kernel.Constr,
  oinfo : DclObligationQedInfo,
  declare_fun : (@engine.UState, @kernel.Constr) -> (
    @kernel.Constant,
    @engine.NamedUniversesEntry,
  ) raise,
  _sec_vars : @sorted_set.SortedSet[String]?,
  uctx : @engine.UState,
) -> OblState raise {
  let { name, num, auto, check_final, } = oinfo
  let prg = match dcl_state_find(pm, name) {
    Some(p) => p
    None => abort("Option.get")
  }
  let { obls, remaining: rem, } = prg.prg_obligations
  let obl = obls[num]
  match obl.obl_status {
    (true, Expand) | (true, Define(true)) => dcl_err_not_transp()
    _ => ()
  }
  let (cst, univs) = declare_fun(uctx, typ)
  let inst = dcl_instance_of_univs(univs)
  let obl = { ..obl, obl_body: Some(DefinedObl(cst, inst)), }
  let prg = dcl_update_global_obligation_uctx(prg, uctx, univs)
  let pm = dcl_update_program_decl_on_defined(
    pm~,
    prg,
    obls,
    num,
    obl,
    rem,
    auto~,
  )
  dcl_do_check_final(pm~, check_final)
  pm
}
